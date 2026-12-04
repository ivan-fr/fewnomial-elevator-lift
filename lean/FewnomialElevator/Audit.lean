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
#print axioms FewnomialElevator.ExponentialSlice.SliceTower.step
#print axioms FewnomialElevator.ExponentialSlice.SliceTower.iterStep
#print axioms FewnomialElevator.ExponentialSlice.expSum_simple_of_strictMono_roots
#print axioms FewnomialElevator.Tower11.tower22_base
#print axioms FewnomialElevator.Tower11.tower11_base
#print axioms FewnomialElevator.Tower11.tower11_inf
#print axioms FewnomialElevator.Tower11.tower11_k6
#print axioms FewnomialElevator.Tower22Slice.exists_sliceTower22
#print axioms FewnomialElevator.WitnessB23Tower.towerB23_k4
#print axioms FewnomialElevator.WitnessB23_14.towerB23_14_base
#print axioms FewnomialElevator.WitnessB23_14.exists_sliceTower_B23_14
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_k2
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_k3
#print axioms FewnomialElevator.MainRecords.record_B23_13
#print axioms FewnomialElevator.MainRecords.record_B23_14
#print axioms FewnomialElevator.MainRecords.record_B24_16
#print axioms FewnomialElevator.MainRecords.record_B24_17
#print axioms FewnomialElevator.MainRecords.record_B25_23
#print axioms FewnomialElevator.MainRecords.record_B26_30
#print axioms FewnomialElevator.MainRecords.record_B34_36
#print axioms FewnomialElevator.MainRecords.record_B35_57
#print axioms FewnomialElevator.MainRecords.record_B36_87
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_k4_all_n
#print axioms FewnomialElevator.MainRecords.record_diag_2
#print axioms FewnomialElevator.MainRecords.record_diag_3
#print axioms FewnomialElevator.MainRecords.record_diag_4
#print axioms FewnomialElevator.MainRecords.record_diag_5
#print axioms FewnomialElevator.MainRecords.record_diag_6
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_n2_ge4
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_n2_all_k
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_n3_ge5
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_n3_all_k
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_n_gt_k
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_k_ge_3n
#print axioms FewnomialElevator.MainRecords.exceeds_binomial_all_k_eventually
