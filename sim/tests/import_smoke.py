#!/usr/bin/env python3
"""R7 stripped-tree and import-origin receipt; never executes a simulation."""
import argparse
from contextlib import contextmanager
import hashlib
import importlib
import importlib.abc
import importlib.machinery
import importlib.util
import json
from pathlib import Path
import site
import sys
import types

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
EXTERNAL_FILES = {'tileviz/tileviz/atam.py', 'tileviz/tileviz/manifest.py',
                  '.tilecc/rebuild/tables/c3_unified_core.py', 'scripts/sim-location-check.py'}


def forbidden_origin(origin, root):
    if not origin or origin in {'built-in', 'frozen'}:
        return False
    p = Path(origin).resolve(); base = Path(root).resolve()
    if p.is_relative_to(base/'sim'/'fixtures'):
        return False
    return any(part == 'plans' or part == 'support' or part.endswith('-support') for part in p.parts)


class NoResearchImports(importlib.abc.MetaPathFinder):
    def __init__(self, root): self.root = Path(root)
    def find_spec(self, fullname, path=None, target=None):
        if fullname.split('.')[0] in {'plans', 'engine2', 'g3_run'}:
            raise ModuleNotFoundError('research-tree production import rejected: '+fullname)
        spec = importlib.machinery.PathFinder.find_spec(fullname, path)
        if spec is not None:
            origins = [spec.origin] + list(spec.submodule_search_locations or [])
            if any(forbidden_origin(p, self.root) for p in origins):
                raise ModuleNotFoundError('plan/support import origin rejected: '+fullname)
        return None


@contextmanager
def guarded_imports(root):
    guard = NoResearchImports(root); sys.meta_path.insert(0, guard)
    try: yield
    finally: sys.meta_path.remove(guard)


def verify_members(root, manifest):
    root = Path(root).resolve(); expected = manifest['source_files']
    if manifest.get('schema') != 'sim-r7-members-v1' or not expected:
        raise ValueError('missing checked stripped-tree manifest')
    for name in expected:
        p = Path(name)
        if p.is_absolute() or '..' in p.parts or not (name.startswith('sim/') or name in EXTERNAL_FILES):
            raise ValueError('unapproved stripped member: '+name)
        if forbidden_origin(root/name, root):
            raise ValueError('research support source tree is present: '+name)
    actual = {}
    for p in sorted(root.rglob('*')):
        if p.is_symlink(): raise ValueError('symlink in stripped tree: '+str(p))
        if p.is_file():
            actual[str(p.relative_to(root))]={'bytes':p.stat().st_size,
                                            'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    if actual != expected:
        raise ValueError('stripped tree/member manifest differs')
    return {'status':'MATCH','source_files':actual,'source_file_count':len(actual),
            'forbidden_plan_support_members':[], 'vendored_fixture_exception':'sim/fixtures only'}


def _load(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    if spec is None or spec.loader is None: raise ImportError(str(path))
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    return module


def smoke(root, member_manifest):
    root=Path(root).resolve()
    if not sys.flags.isolated or site.ENABLE_USER_SITE:
        raise ValueError('isolated mode with user site disabled is required')
    members=verify_members(root,member_manifest)
    sys.path.insert(0,str(root))
    optional_inputs = {}
    with guarded_imports(root):
        modules={name:importlib.import_module(name) for name in ['sim.core','sim.reference','sim.mw17']}
        # C3 is not a Python package path; tileviz's renderer package has optional
        # plotting dependencies. Import only the real compatibility wrapper with
        # its one stdlib manifest dependency, recording that scope explicitly.
        pkg=types.ModuleType('_r7_tileviz_wrapper');pkg.__path__=[str(root/'tileviz/tileviz')]
        sys.modules[pkg.__name__]=pkg
        _load(pkg.__name__+'.manifest',root/'tileviz/tileviz/manifest.py')
        modules['tileviz.atam']=_load(pkg.__name__+'.atam',root/'tileviz/tileviz/atam.py')
        c3_path = root / '.tilecc/rebuild/tables/c3_unified_core.py'
        if c3_path.is_file():
            modules['c3_wrapper']=_load('_r7_c3_wrapper',c3_path)
        else:
            optional_inputs['c3_wrapper'] = {
                'status':'SKIP', 'reason':'Private compatibility wrapper is not distributed',
                'relative_path':str(c3_path.relative_to(root))}
    origins={}
    for name,module in modules.items():
        p=Path(module.__file__).resolve()
        if not p.is_relative_to(root) or forbidden_origin(p,root):
            raise ValueError('production module escaped stripped source: '+name)
        origins[name]={'module_name':module.__name__,'__file__':str(p),
                       'relative_path':str(p.relative_to(root)),
                       'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    transitive = {}
    for name, module in list(sys.modules.items()):
        raw = getattr(module, '__file__', None)
        if raw and forbidden_origin(raw, root):
            raise ValueError('transitive plan/support module loaded: '+name)
        if raw and (name == 'sim' or name.startswith('sim.')):
            p = Path(raw).resolve()
            if not p.is_relative_to(root):
                raise ValueError('maintained module escaped stripped root: '+name)
            transitive[name]={'__file__':str(p),'relative_path':str(p.relative_to(root)),
                              'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    after = verify_members(root, member_manifest)
    if after != members:
        raise ValueError('source mutated during import smoke')
    if any(forbidden_origin(p,root) for p in sys.path if p):
        raise ValueError('research path in isolated sys.path')
    return {'schema':'sim-r7-import-receipt-v1','status':'MATCH','scope':'stripped runtime import gate, not simulation or renderer import',
            'sys.executable':sys.executable,'resolved_executable':str(Path(sys.executable).resolve()),
            'sys.version':sys.version,'sys.path':list(sys.path),'isolated':sys.flags.isolated,'dont_write_bytecode':sys.dont_write_bytecode,
            'user_site_enabled':site.ENABLE_USER_SITE,'module_origins':origins,
            'optional_inputs':optional_inputs,
            'transitive_sim_module_origins':transitive,'package_members':members,'source_hashes_unchanged_after_import':True,
            'wrapper_import_scope':'actual tileviz.atam and optional C3 wrapper; availability recorded in optional_inputs; tileviz plotting entry is not imported'}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--member-manifest',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    result=smoke(ROOT,json.loads(a.member_manifest.read_text()))
    result['member_manifest_sha256']=hashlib.sha256(a.member_manifest.read_bytes()).hexdigest()
    a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
