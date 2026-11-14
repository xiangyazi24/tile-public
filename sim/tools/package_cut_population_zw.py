#!/usr/bin/env python3
"""Package frozen Git bytes, finite saved inputs."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import zlib


def sha(data):return hashlib.sha256(data).hexdigest()


def validate_input_layout(files):
    """Keep the original data layout and expose the wrapper's exact root alias."""
    support='plans/conj14/case3/505-support/'
    raw=files[support+'input-pack-manifest.json'];manifest=json.loads(raw)
    for record in manifest['entries']:
        data=files[record['archive_relative_path']]
        if len(data)!=record['bytes'] or sha(data)!=record['sha256']:
            raise ValueError('saved input member mismatch: '+record['archive_relative_path'])
    if sha(files[support+'input-inventory.json'])!=manifest['inventory_sha256']:
        raise ValueError('saved inventory identity mismatch')
    files['input-pack-manifest.json']=raw
    return manifest


def git_evidence(root, commit):
    """Exact original objects sufficient for the two registry evidence paths."""
    files={};objects={};revisions={}
    for rev in (commit,'aa76105ac9cbf0f764fcb80e5da537549fcce576'):
        def oid(spec):return subprocess.check_output(['git','rev-parse',spec],cwd=root,text=True).strip()
        exact=oid(rev);path='sim/mw17/c3_ledger.py'
        ids=[exact,oid(exact+'^{tree}'),oid(exact+':sim'),oid(exact+':sim/mw17'),oid(exact+':'+path)]
        revisions[exact]={'path':path,'blob_oid':ids[-1]}
        for obj in ids:
            kind=subprocess.check_output(['git','cat-file','-t',obj],cwd=root,text=True).strip()
            raw=subprocess.check_output(['git','cat-file',kind,obj],cwd=root)
            wire=(kind+' '+str(len(raw))).encode()+b'\0'+raw
            if hashlib.sha1(wire).hexdigest()!=obj:raise ValueError('Git object identity mismatch')
            files['.git/objects/'+obj[:2]+'/'+obj[2:]]=zlib.compress(wire)
            objects[obj]={'type':kind,'raw_bytes':len(raw),'raw_sha256':sha(raw)}
        revisions[exact]['blob_sha256']=objects[ids[-1]]['raw_sha256']
    files['.git/HEAD']=b'ref: refs/heads/frozen\n'
    files['.git/refs/heads/frozen']=(commit+'\n').encode()
    files['.git/config']=b'[core]\n repositoryformatversion = 0\n bare = false\n'
    manifest={'scope':'explicitly partial real original Git object store; only named evidence paths',
              'HEAD':commit,'revisions':revisions,'objects':objects}
    files['git-evidence-manifest.json']=json.dumps(manifest,sort_keys=True).encode()
    return files,manifest


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--source-commit',required=True);p.add_argument('--data-tar',type=Path,required=True)
    p.add_argument('--recovery-dir',type=Path)
    p.add_argument('--git-runtime-tar',type=Path,required=True)
    p.add_argument('--rg-release-tar',type=Path,required=True)
    p.add_argument('--rg-release-checksum',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();root=Path(__file__).resolve().parents[2]
    commit=subprocess.check_output(['git','rev-parse',a.source_commit],cwd=root,text=True).strip()
    paths=['sim','scripts/sim-location-check.py','scripts/case3_free_face_scan.py',
           'tileviz/tileviz/atam.py','tileviz/tileviz/manifest.py','.tilecc/rebuild/tables/c3_unified_core.py']
    archived=subprocess.check_output(['git','archive',commit,*paths],cwd=root)
    files={};modes={}
    with tarfile.open(fileobj=io.BytesIO(archived)) as t:
        for m in t:
            if m.isdir():continue
            if not m.isfile():raise ValueError('nonregular frozen source: '+m.name)
            files[m.name]=t.extractfile(m).read();modes[m.name]=m.mode
    source_paths=set(files)
    source={'schema':'sim-source-identity-v1','package_dirty':False,'source_commit':commit,
        'python_files':{n[4:]:sha(b) for n,b in files.items() if n.startswith('sim/') and n.endswith('.py')},
        'runtime_files':{n:sha(files[n]) for n in ('tileviz/tileviz/atam.py','.tilecc/rebuild/tables/c3_unified_core.py',
                         'tileviz/tileviz/manifest.py','sim/provenance.json','sim/migration-manifest.json')}}
    data_bytes=a.data_tar.read_bytes()
    if sha(data_bytes)!='456c96b6065428692275bcbf54b171286c77fee6d12bfe16c77306610927c238':raise ValueError('data tar pin mismatch')
    with tarfile.open(fileobj=io.BytesIO(data_bytes)) as t:
        for m in t:
            if m.isdir():continue
            if not m.isfile() or m.name.startswith('/') or '..' in Path(m.name).parts:raise ValueError('unsafe input member')
            data=t.extractfile(m).read()
            if m.name in files and files[m.name]!=data:raise ValueError('input would overwrite frozen source: '+m.name)
            files[m.name]=data;modes.setdefault(m.name,m.mode)
    validate_input_layout(files)
    release=a.rg_release_tar.read_bytes();expected=a.rg_release_checksum.read_text().split()[0]
    if sha(release)!=expected:raise ValueError('primary rg release checksum mismatch')
    with tarfile.open(fileobj=io.BytesIO(release)) as t:
        rg=t.extractfile('ripgrep-14.1.1-x86_64-unknown-linux-musl/rg').read()
    if rg[:4]!=b'\x7fELF':raise ValueError('Linux rg executable required')
    files['runtime/bin/rg']=rg;modes['runtime/bin/rg']=0o755
    runtime={'version':'14.1.1','origin':'https://github.com/BurntSushi/ripgrep/releases/download/14.1.1/',
             'archive_name':a.rg_release_tar.name,'archive_sha256':sha(release),
             'primary_checksum_file_sha256':sha(a.rg_release_checksum.read_bytes()),
             'files':{'bin/rg':{'bytes':len(rg),'sha256':sha(rg)}}}
    git_runtime_bytes=a.git_runtime_tar.read_bytes()
    if sha(git_runtime_bytes)!='5c05ba5473ed0c2967aaf013d60302a5f320b43308bc6f5afe9fe0bf66a1b6c1':
        raise ValueError('pinned genuine Git runtime archive mismatch')
    with tarfile.open(fileobj=io.BytesIO(git_runtime_bytes)) as t:
        git_runtime=json.load(t.extractfile('manifest.json'))
        for n,r in git_runtime['files'].items():
            b=t.extractfile(n).read()
            if len(b)!=r['bytes'] or sha(b)!=r['sha256']:raise ValueError('Git runtime member mismatch: '+n)
            if n.startswith('/') or '..' in Path(n).parts:raise ValueError('unsafe runtime path')
            target='runtime/'+n
            if target in files and files[target]!=b:raise ValueError('runtime collision')
            files[target]=b;modes[target]=0o755 if n.startswith('bin/') else 0o644
            runtime['files'][n]=r
    runtime['git_runtime']=git_runtime
    runtime['git_runtime_archive_sha256']=sha(git_runtime_bytes)
    files['runtime/manifest.json']=json.dumps(runtime,sort_keys=True).encode()
    git_files,git_manifest=git_evidence(root,commit);files.update(git_files)
    if a.recovery_dir:
        recovery_manifest=(a.recovery_dir/'manifest.json').read_bytes()
        recovery=json.loads(recovery_manifest)
        for name,pin in recovery['files'].items():
            if name.startswith('/') or '..' in Path(name).parts:raise ValueError('unsafe recovery input path')
            b=(a.recovery_dir/name).read_bytes()
            if len(b)!=pin['bytes'] or sha(b)!=pin['sha256']:raise ValueError('recovery member pin mismatch')
            files['recovery/'+name]=b
        files['recovery/manifest.json']=recovery_manifest
    files['source-identity.json']=json.dumps(source,sort_keys=True).encode()
    manifest={'runtime':runtime,'git_evidence':git_manifest,'source_commit':commit,'data_tar_sha256':sha(data_bytes),'files':{
        n:{'bytes':len(b),'sha256':sha(b),'source':'GIT_BLOB' if n in source_paths else 'PINNED_DATA_OR_RUNTIME'} for n,b in sorted(files.items())}}
    files['package-manifest.json']=json.dumps(manifest,sort_keys=True).encode()
    if a.out.exists():raise FileExistsError(a.out)
    with tarfile.open(a.out,'w') as t:
        for n,b in sorted(files.items()):
            m=tarfile.TarInfo(n);m.size=len(b);m.mode=modes.get(n,0o644);m.mtime=0
            t.addfile(m,io.BytesIO(b))
    h=hashlib.sha256()
    with a.out.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    archive_sha=h.hexdigest()
    receipt=dict(manifest,archive={'path':str(a.out),'bytes':a.out.stat().st_size,'sha256':archive_sha})
    a.out.with_suffix(a.out.suffix+'.manifest.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    print(json.dumps(receipt['archive']))


if __name__=='__main__':main()
