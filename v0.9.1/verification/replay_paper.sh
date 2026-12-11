#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake --wfail build > verification/PAPER-CHECKPOINT-BUILD.txt 2>&1 || {
  tail -50 verification/PAPER-CHECKPOINT-BUILD.txt >&2; exit 1;
}
for audit in AuditCompletion AuditNormMarkov AuditPaperCheckpoint AuditInverseCheckpoint AuditCurvatureCheckpoint AuditSharpCurvatureCheckpoint AuditRemainingCheckpoint AuditDiniWitnessCheckpoint AuditGeneralCornerCheckpoint AuditAlignedAndUniformCheckpoint AuditFiniteLowerCheckpoint AuditPlanarNormCornerCheckpoint AuditQuotientCheckpoint AuditGrowingOrderCheckpoint AuditSmoothBlocksCheckpoint AuditSmoothSharpCheckpoint AuditRSExactCheckpoint AuditStabilityFull; do
  out="verification/PAPER-CHECKPOINT-$audit.log"
  lake env lean -DwarningAsError=true "$audit.lean" > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
done
python3 verification/check_paper_audits.py
