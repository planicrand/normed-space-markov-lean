"""Fail closed on a failed build, proof placeholders, or nonstandard audited axioms."""
import re
from pathlib import Path
root = Path(__file__).resolve().parent.parent
logs = [root / 'verification' / ('PAPER-CHECKPOINT-' + p + '.log')
        for p in ['AuditCompletion', 'AuditNormMarkov', 'AuditPaperCheckpoint', 'AuditInverseCheckpoint', 'AuditCurvatureCheckpoint', 'AuditSharpCurvatureCheckpoint', 'AuditRemainingCheckpoint', 'AuditDiniWitnessCheckpoint', 'AuditGeneralCornerCheckpoint', 'AuditAlignedAndUniformCheckpoint', 'AuditFiniteLowerCheckpoint', 'AuditPlanarNormCornerCheckpoint', 'AuditQuotientCheckpoint', 'AuditGrowingOrderCheckpoint', 'AuditSmoothBlocksCheckpoint', 'AuditSmoothSharpCheckpoint', 'AuditRSExactCheckpoint', 'AuditStabilityFull']]
expected = {'propext', 'Classical.choice', 'Quot.sound'}
checked = set()
for path in logs:
    s = path.read_text()
    assert not re.search(r'\b(?:error|warning):|sorryAx', s), path
    assert 'depends on axioms:' in s, path
    observed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s))
    no_axioms = re.findall(r"'([^']+)' does not depend on any axioms", s)
    observed.update((name, '') for name in no_axioms)
    audit = root / (path.stem.removeprefix('PAPER-CHECKPOINT-') + '.lean')
    required = set(re.findall(r'^#print axioms\s+(\S+)', audit.read_text(), re.M))
    assert required and set(observed) == required, (audit, required - set(observed), set(observed) - required)
    for name, axioms in observed.items():
        deps = {x.strip() for x in axioms.split(',') if x.strip()}
        assert deps <= expected, (name, deps - expected)
        checked.add(name)
for path in root.glob('*.lean'):
    assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:by\s+sorry|by\s+admit|sorryAx)\b', path.read_text()), path
build = (root / 'verification/PAPER-CHECKPOINT-BUILD.txt').read_text()
assert 'Build completed successfully' in build
assert not re.search(r'\b(?:error|warning):|sorryAx', build)
print(f'{len(checked)} distinct audited declarations, standard axioms only.')
