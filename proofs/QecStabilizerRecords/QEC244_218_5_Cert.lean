import QECSoundnessD5
import QEC244_218_5_Def
import QEC244_218_5_Chunk00
import QEC244_218_5_Chunk01
import QEC244_218_5_Chunk02
import QEC244_218_5_Chunk03
import QEC244_218_5_Chunk04
import QEC244_218_5_Chunk05
import QEC244_218_5_Chunk06
import QEC244_218_5_Chunk07
open QECSoundnessD5 QEC244_218_5
namespace QEC244_218_5_Cert

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem checkTree_combine {n r mask st : Nat} {tl tr : BTree} {a b c : Nat}
    (hl : checkTree n r mask st tl a = b) (hr : checkTree n r mask st tr b = c) :
    checkTree n r mask st (.N tl tr) a = c := by
  simp only [checkTree, hl, hr]

theorem size_combine {tl tr : BTree} {a b : Nat}
    (hl : tl.size = a) (hr : tr.size = b) : (BTree.N tl tr).size = a + b := by
  simp only [BTree.size, hl, hr]

def fullTree : BTree :=
  (BTree.N (BTree.N (BTree.N QEC244_218_5_Chunk00.tree QEC244_218_5_Chunk01.tree) (BTree.N QEC244_218_5_Chunk02.tree QEC244_218_5_Chunk03.tree)) (BTree.N (BTree.N QEC244_218_5_Chunk04.tree QEC244_218_5_Chunk05.tree) (BTree.N QEC244_218_5_Chunk06.tree QEC244_218_5_Chunk07.tree)))

theorem fullTree_check : checkTree codeN codeR synMask synTbl_code fullTree 1 = 67108847 :=
  (checkTree_combine (checkTree_combine (checkTree_combine QEC244_218_5_Chunk00.check_eq QEC244_218_5_Chunk01.check_eq) (checkTree_combine QEC244_218_5_Chunk02.check_eq QEC244_218_5_Chunk03.check_eq)) (checkTree_combine (checkTree_combine QEC244_218_5_Chunk04.check_eq QEC244_218_5_Chunk05.check_eq) (checkTree_combine QEC244_218_5_Chunk06.check_eq QEC244_218_5_Chunk07.check_eq)))

theorem fullTree_size : fullTree.size = countValid codeN := by
  have h := (size_combine (size_combine (size_combine QEC244_218_5_Chunk00.size_eq QEC244_218_5_Chunk01.size_eq) (size_combine QEC244_218_5_Chunk02.size_eq QEC244_218_5_Chunk03.size_eq)) (size_combine (size_combine QEC244_218_5_Chunk04.size_eq QEC244_218_5_Chunk05.size_eq) (size_combine QEC244_218_5_Chunk06.size_eq QEC244_218_5_Chunk07.size_eq)))
  unfold fullTree
  rw [h]
  rfl

theorem dist_ok : PureDistanceAtLeast5 G_code := by
  apply pureDistanceAtLeast5_of_btree (by omega) G_code synTbl_code fullTree synTbl_ok fullTree_size
  have h := fullTree_check
  change checkTree codeN codeR synMask synTbl_code fullTree 1 < 2 ^ (codeR + 1)
  rw [h]
  unfold codeR
  omega

/-- World-record pure [[244, 218, 5]] binary quantum stabilizer code (zero semantic gap). -/
theorem world_record_qec_244_218_5 :
    AllCommute G_code ∧ LinearIndependentZ2 G_code ∧ PureDistanceAtLeast5 G_code :=
  ⟨comm_ok, rank_ok, dist_ok⟩

end QEC244_218_5_Cert

#print axioms QEC244_218_5_Cert.world_record_qec_244_218_5
#print axioms QECSoundnessD5.neg_ctrl_comm
#print axioms QECSoundnessD5.neg_ctrl_rank
#print axioms QECSoundnessD5.neg_ctrl_dist
