"""Versioned executable contracts; reject unsupported major versions."""
VERSIONS = {
    'physical_semantics_version': 'atam-global-strength/1.0.0',
    'policy_schema_version': 'explicit-policy/1.0.0',
    'model_adapter_version': 'mw17-engine2/1.0.0',
    'observer_version': 'sim-e-gb/1.0.0',
    'legacy_normalization_version': 'full-face-alias/1.0.0',
}

def validate_versions(supplied):
    for key, value in supplied.items():
        if key not in VERSIONS:
            raise ValueError('unknown versioned contract: ' + key)
        expected = VERSIONS[key]
        try:
            family, number = value.rsplit('/', 1)
            major = number.split('.')[0]
        except (AttributeError, ValueError):
            raise ValueError('malformed contract version')
        if family != expected.rsplit('/', 1)[0] or major != '1':
            raise ValueError('unsupported contract major: ' + str(value))
    return dict(VERSIONS, **supplied)
