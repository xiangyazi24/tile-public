"""Scheduling/diagnostic choices over an already computed legal candidate set.

No mode changes physical legality. A fail-fast error is a policy outcome.
"""
MODES=('retain_all','fail_fast','choose_min_and_log','expected_singleton')


def select(candidates, mode, *, key=None, expected=None):
    if mode not in MODES:
        raise ValueError('unsupported policy mode')
    choices=list(candidates)
    report={'policy':mode,'legal_choices':choices,'candidate_count':len(choices),
            'competition':len(choices)>1,'physical_illegality_claim':False}
    if mode=='retain_all':
        report.update(status='RETAIN_ALL',selected=choices)
    elif mode=='fail_fast':
        report.update(status='POLICY_ABORT' if len(choices)>1 else 'SELECTED' if choices else 'EMPTY',
                      selected=choices if len(choices)<=1 else [])
    elif mode=='choose_min_and_log':
        report.update(status='SELECTED' if choices else 'EMPTY',
                      selected=[min(choices,key=key)] if choices else [])
    else:
        match=len(choices)==1 and choices[0]==expected
        report.update(status='MATCH' if match else 'DIVERGENCE',
                      selected=choices if match else [],expected=expected)
    return report
