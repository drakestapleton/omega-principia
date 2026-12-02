import AndwRecords.ProductPartitionCore
import AndwRecords.Comp_OUR_K7
import AndwRecords.Comp_OUR_K4
import AndwRecords.Comp_OUR_K5
import AndwRecords.Comp_OUR_S4
import AndwRecords.Comp_OUR_S3
import AndwRecords.Comp_OUR_M1
import AndwRecords.Comp_OUR_K1
import AndwRecords.Comp_LS13
import AndwRecords.Comp_LS15m1
import AndwRecords.Comp_B12_4_b
import AndwRecords.Comp_B12_4_ad
import AndwRecords.Comp_B12_6_j
import AndwRecords.Comp_B13_4_bo
import AndwRecords.Comp_B13_4_fq
import AndwRecords.Comp_B13_5_aro
import AndwRecords.Comp_B13_5_aty
import AndwRecords.Comp_B13_6_ahp
import AndwRecords.Comp_B13_6_zj
import AndwRecords.Comp_B14_4_dh
import AndwRecords.Comp_B14_4_dt
import AndwRecords.Comp_B14_4_eu
import AndwRecords.Comp_B14_4_iw
import AndwRecords.Comp_B14_4_nl
import AndwRecords.Comp_B14_5_aum
import AndwRecords.Comp_B14_6_aau
import AndwRecords.Comp_B14_6_aqc
import AndwRecords.Comp_B14_7_avx
import AndwRecords.Comp_B14_7_bda
import AndwRecords.Comp_K_even_12
import AndwRecords.Comp_K_odd_13
import AndwRecords.Comp_K_even_14

namespace AndwRecords

/-- World-record lower bound A,25,4,12: A(25, 4, 12) >= 231654
    (strictly improves checked 2026-12-01 bound 231554 [Ra] by +100). -/
theorem world_record_A_25_4_12 : HasConstantWeightCode 25 4 12 231654 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 12) (CodePartition.complement (by omega : 1 ≤ 13) (triv1Partition 13)))
    (addLayer (buildLayer part_K_even_12 (CodePartition.complement (by omega : 3 ≤ 13) part_LS13))
    (addLayer (buildLayer part_B12_4_b (CodePartition.complement (by omega : 5 ≤ 13) part_B13_5_aro))
    (addLayer (buildLayer part_B12_6_j part_OUR_K7)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 12) part_B12_4_b) part_B13_4_fq)
    (addLayer (buildLayer (CodePartition.complement (by omega : 2 ≤ 12) part_K_even_12) part_K_odd_13)
    (addLayer (buildLayer (CodePartition.complement (by omega : 0 ≤ 12) (triv0Partition 12)) (triv0Partition 13))
    (emptyUnion 12 13 12 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,26,4,12: A(26, 4, 12) >= 402372
    (strictly improves checked 2026-12-01 bound 402141 [Ra] by +231). -/
theorem world_record_A_26_4_12 : HasConstantWeightCode 26 4 12 402372 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 12) (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14))
    (addLayer (buildLayer part_K_even_12 (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_iw))
    (addLayer (buildLayer part_B12_4_ad (CodePartition.complement (by omega : 6 ≤ 14) part_OUR_K4))
    (addLayer (buildLayer part_B12_6_j part_OUR_K5)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 12) part_B12_4_b) part_B14_4_nl)
    (addLayer (buildLayer (CodePartition.complement (by omega : 2 ≤ 12) part_K_even_12) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 0 ≤ 12) (triv0Partition 12)) (triv0Partition 14))
    (emptyUnion 12 14 12 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,27,4,10: A(27, 4, 10) >= 334992
    (strictly improves checked 2026-12-01 bound 334868 [Ra] by +124). -/
theorem world_record_A_27_4_10 : HasConstantWeightCode 27 4 10 334992 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 13) (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_eu))
    (addLayer (buildLayer part_K_odd_13 (CodePartition.complement (by omega : 6 ≤ 14) part_B14_6_aqc))
    (addLayer (buildLayer part_B13_4_bo part_OUR_S4)
    (addLayer (buildLayer part_B13_6_zj part_B14_4_dh)
    (addLayer (buildLayer (CodePartition.complement (by omega : 5 ≤ 13) part_B13_5_aty) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 3 ≤ 13) part_LS13) (triv0Partition 14))
    (emptyUnion 13 14 10 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,27,4,12: A(27, 4, 12) >= 686332
    (strictly improves checked 2026-12-01 bound 686227 [Ra] by +105). -/
theorem world_record_A_27_4_12 : HasConstantWeightCode 27 4 12 686332 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 13) (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14))
    (addLayer (buildLayer part_K_odd_13 (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_dt))
    (addLayer (buildLayer part_B13_4_bo (CodePartition.complement (by omega : 6 ≤ 14) part_OUR_S4))
    (addLayer (buildLayer part_B13_6_ahp part_OUR_S3)
    (addLayer (buildLayer (CodePartition.complement (by omega : 5 ≤ 13) part_B13_5_aty) part_B14_4_dh)
    (addLayer (buildLayer (CodePartition.complement (by omega : 3 ≤ 13) part_LS13) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 1 ≤ 13) (triv1Partition 13)) (triv0Partition 14))
    (emptyUnion 13 14 12 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,27,4,13: A(27, 4, 13) >= 791677
    (strictly improves checked 2026-12-01 bound 791536 [Ra] by +141). -/
theorem world_record_A_27_4_13 : HasConstantWeightCode 27 4 13 791677 := by
  let u :=
    (addLayer (buildLayer (triv1Partition 13) (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14))
    (addLayer (buildLayer part_LS13 (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_iw))
    (addLayer (buildLayer part_B13_5_aty (CodePartition.complement (by omega : 6 ≤ 14) part_OUR_S4))
    (addLayer (buildLayer (CodePartition.complement (by omega : 6 ≤ 13) part_B13_6_ahp) part_OUR_S3)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 13) part_B13_4_bo) part_B14_4_dh)
    (addLayer (buildLayer (CodePartition.complement (by omega : 2 ≤ 13) part_K_odd_13) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 0 ≤ 13) (triv0Partition 13)) (triv0Partition 14))
    (emptyUnion 13 14 13 1)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,28,4,9: A(28, 4, 9) >= 263089
    (strictly improves checked 2026-12-01 bound 263008 [p] by +81). -/
theorem world_record_A_28_4_9 : HasConstantWeightCode 28 4 9 263089 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 14) (CodePartition.complement (by omega : 5 ≤ 14) part_OUR_M1))
    (addLayer (buildLayer part_K_even_14 part_B14_7_avx)
    (addLayer (buildLayer part_B14_4_eu part_OUR_M1)
    (addLayer (buildLayer part_B14_6_aqc part_LS15m1)
    (addLayer (buildLayer (CodePartition.complement (by omega : 6 ≤ 14) part_B14_6_aqc) (triv1Partition 14))
    (emptyUnion 14 14 9 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,28,4,10: A(28, 4, 10) >= 509014
    (strictly improves checked 2026-12-01 bound 508998 [Ra] by +16). -/
theorem world_record_A_28_4_10 : HasConstantWeightCode 28 4 10 509014 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 14) (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_eu))
    (addLayer (buildLayer part_K_even_14 (CodePartition.complement (by omega : 6 ≤ 14) part_B14_6_aqc))
    (addLayer (buildLayer part_B14_4_eu part_OUR_K1)
    (addLayer (buildLayer part_OUR_K1 part_B14_4_eu)
    (addLayer (buildLayer (CodePartition.complement (by omega : 6 ≤ 14) part_B14_6_aqc) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_eu) (triv0Partition 14))
    (emptyUnion 14 14 10 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,28,4,12: A(28, 4, 12) >= 1167971
    (strictly improves checked 2026-12-01 bound 1167955 [Ra] by +16). -/
theorem world_record_A_28_4_12 : HasConstantWeightCode 28 4 12 1167971 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 14) (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14))
    (addLayer (buildLayer part_K_even_14 (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_dt))
    (addLayer (buildLayer part_B14_4_eu (CodePartition.complement (by omega : 6 ≤ 14) part_OUR_K1))
    (addLayer (buildLayer part_B14_6_aau part_B14_6_aau)
    (addLayer (buildLayer (CodePartition.complement (by omega : 6 ≤ 14) part_OUR_K1) part_B14_4_eu)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_dt) part_K_even_14)
    (addLayer (buildLayer (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14) (triv0Partition 14))
    (emptyUnion 14 14 12 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-- World-record lower bound A,28,4,13: A(28, 4, 13) >= 1421001
    (strictly improves checked 2026-12-01 bound 1420920 [p] by +81). -/
theorem world_record_A_28_4_13 : HasConstantWeightCode 28 4 13 1421001 := by
  let u :=
    (addLayer (buildLayer (triv0Partition 14) (CodePartition.complement (by omega : 1 ≤ 14) (triv1Partition 14)))
    (addLayer (buildLayer part_K_even_14 (CodePartition.complement (by omega : 3 ≤ 14) part_LS15m1))
    (addLayer (buildLayer part_B14_4_eu (CodePartition.complement (by omega : 5 ≤ 14) part_OUR_M1))
    (addLayer (buildLayer part_B14_6_aau part_B14_7_bda)
    (addLayer (buildLayer (CodePartition.complement (by omega : 6 ≤ 14) part_B14_6_aau) part_B14_5_aum)
    (addLayer (buildLayer (CodePartition.complement (by omega : 4 ≤ 14) part_B14_4_dt) part_LS15m1)
    (addLayer (buildLayer (CodePartition.complement (by omega : 2 ≤ 14) part_K_even_14) (triv1Partition 14))
    (emptyUnion 14 14 13 0)
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide))
  exact hasConstantWeightCode_cast (by decide) (by decide) u.toHasConstantWeightCode

/-! ### Axiom Audit of All 9 World-Record Theorems and 4 Negative Controls -/

#print axioms world_record_A_25_4_12
#print axioms world_record_A_26_4_12
#print axioms world_record_A_27_4_10
#print axioms world_record_A_27_4_12
#print axioms world_record_A_27_4_13
#print axioms world_record_A_28_4_9
#print axioms world_record_A_28_4_10
#print axioms world_record_A_28_4_12
#print axioms world_record_A_28_4_13
#print axioms neg_ctrl_1_dist2_collision_rejected
#print axioms neg_ctrl_2_wrong_weight_rejected
#print axioms neg_ctrl_3_overstated_count_rejected
#print axioms neg_ctrl_4_impossible_A442_ge_3

end AndwRecords
