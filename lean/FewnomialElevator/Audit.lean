import FewnomialElevator.MainRecords

/-!
# Axiom & Purity Audit

Running `lake env lean FewnomialElevator/Audit.lean` prints the exact axioms used by
every headline theorem. Only the three standard Lean 4 / Mathlib axioms
`[propext, Classical.choice, Quot.sound]` are permitted (ZERO `sorryAx`, ZERO
`Lean.ofReduceBool` / `Lean.trustCompiler`).
-/

#print axioms FewnomialElevator.NestedTower.elevatorLift
#print axioms FewnomialElevator.NestedTower.iteratedLift
#print axioms FewnomialElevator.Tower11.tower22_base
#print axioms FewnomialElevator.Tower11.tower11_base
#print axioms FewnomialElevator.Tower11.tower11_inf
#print axioms FewnomialElevator.Tower11.tower11_k6
#print axioms FewnomialElevator.WitnessB23Tower.towerB23_k4
#print axioms FewnomialElevator.MainRecords.beats_bihan_k2
#print axioms FewnomialElevator.MainRecords.beats_bihan_k3
#print axioms FewnomialElevator.MainRecords.record_B23_13
#print axioms FewnomialElevator.MainRecords.record_B24_16
#print axioms FewnomialElevator.MainRecords.record_B34_36
#print axioms FewnomialElevator.MainRecords.beats_bihan_k4_all_n
#print axioms FewnomialElevator.MainRecords.record_diag_2
#print axioms FewnomialElevator.MainRecords.record_diag_3
#print axioms FewnomialElevator.MainRecords.record_diag_4
#print axioms FewnomialElevator.MainRecords.record_diag_5
#print axioms FewnomialElevator.MainRecords.record_diag_6
#print axioms FewnomialElevator.MainRecords.beats_bihan_all_k_eventually
