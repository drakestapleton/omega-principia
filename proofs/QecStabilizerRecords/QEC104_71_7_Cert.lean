import QECSoundness
import QEC104_71_7_Def
import QEC104_71_7_Chunk00
import QEC104_71_7_Chunk01
import QEC104_71_7_Chunk02
import QEC104_71_7_Chunk03
import QEC104_71_7_Chunk04
import QEC104_71_7_Chunk05
import QEC104_71_7_Chunk06
import QEC104_71_7_Chunk07
import QEC104_71_7_Chunk08
import QEC104_71_7_Chunk09
import QEC104_71_7_Chunk10
import QEC104_71_7_Chunk11
import QEC104_71_7_Chunk12
import QEC104_71_7_Chunk13
import QEC104_71_7_Chunk14
import QEC104_71_7_Chunk15
import QEC104_71_7_Chunk16
import QEC104_71_7_Chunk17
import QEC104_71_7_Chunk18
import QEC104_71_7_Chunk19
import QEC104_71_7_Chunk20
import QEC104_71_7_Chunk21
import QEC104_71_7_Chunk22
import QEC104_71_7_Chunk23
import QEC104_71_7_Chunk24
import QEC104_71_7_Chunk25
import QEC104_71_7_Chunk26
import QEC104_71_7_Chunk27
import QEC104_71_7_Chunk28
import QEC104_71_7_Chunk29
import QEC104_71_7_Chunk30
import QEC104_71_7_Chunk31

open QECSoundness
open QEC104_71_7

namespace QEC104_71_7_Cert

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem checkTree_combine {n r m tbl : Nat} {a b : BTree} {p0 p1 p2 : Nat}
    (ha : checkTree n r m tbl a p0 = p1) (hb : checkTree n r m tbl b p1 = p2) :
    checkTree n r m tbl (BTree.N a b) p0 = p2 := by
  simp only [checkTree, ha, hb]

theorem size_combine {a b : BTree} {sa sb : Nat}
    (ha : a.size = sa) (hb : b.size = sb) :
    (BTree.N a b).size = sa + sb := by
  simp only [BTree.size, ha, hb]

def fullTree : BTree := (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N QEC104_71_7_Chunk00.tree QEC104_71_7_Chunk01.tree) (BTree.N QEC104_71_7_Chunk02.tree QEC104_71_7_Chunk03.tree)) (BTree.N (BTree.N QEC104_71_7_Chunk04.tree QEC104_71_7_Chunk05.tree) (BTree.N QEC104_71_7_Chunk06.tree QEC104_71_7_Chunk07.tree))) (BTree.N (BTree.N (BTree.N QEC104_71_7_Chunk08.tree QEC104_71_7_Chunk09.tree) (BTree.N QEC104_71_7_Chunk10.tree QEC104_71_7_Chunk11.tree)) (BTree.N (BTree.N QEC104_71_7_Chunk12.tree QEC104_71_7_Chunk13.tree) (BTree.N QEC104_71_7_Chunk14.tree QEC104_71_7_Chunk15.tree)))) (BTree.N (BTree.N (BTree.N (BTree.N QEC104_71_7_Chunk16.tree QEC104_71_7_Chunk17.tree) (BTree.N QEC104_71_7_Chunk18.tree QEC104_71_7_Chunk19.tree)) (BTree.N (BTree.N QEC104_71_7_Chunk20.tree QEC104_71_7_Chunk21.tree) (BTree.N QEC104_71_7_Chunk22.tree QEC104_71_7_Chunk23.tree))) (BTree.N (BTree.N (BTree.N QEC104_71_7_Chunk24.tree QEC104_71_7_Chunk25.tree) (BTree.N QEC104_71_7_Chunk26.tree QEC104_71_7_Chunk27.tree)) (BTree.N (BTree.N QEC104_71_7_Chunk28.tree QEC104_71_7_Chunk29.tree) (BTree.N QEC104_71_7_Chunk30.tree QEC104_71_7_Chunk31.tree)))))

theorem fullTree_size : fullTree.size = countValid 104 := by
  have h := (size_combine (size_combine (size_combine (size_combine (size_combine QEC104_71_7_Chunk00.size_ok QEC104_71_7_Chunk01.size_ok) (size_combine QEC104_71_7_Chunk02.size_ok QEC104_71_7_Chunk03.size_ok)) (size_combine (size_combine QEC104_71_7_Chunk04.size_ok QEC104_71_7_Chunk05.size_ok) (size_combine QEC104_71_7_Chunk06.size_ok QEC104_71_7_Chunk07.size_ok))) (size_combine (size_combine (size_combine QEC104_71_7_Chunk08.size_ok QEC104_71_7_Chunk09.size_ok) (size_combine QEC104_71_7_Chunk10.size_ok QEC104_71_7_Chunk11.size_ok)) (size_combine (size_combine QEC104_71_7_Chunk12.size_ok QEC104_71_7_Chunk13.size_ok) (size_combine QEC104_71_7_Chunk14.size_ok QEC104_71_7_Chunk15.size_ok)))) (size_combine (size_combine (size_combine (size_combine QEC104_71_7_Chunk16.size_ok QEC104_71_7_Chunk17.size_ok) (size_combine QEC104_71_7_Chunk18.size_ok QEC104_71_7_Chunk19.size_ok)) (size_combine (size_combine QEC104_71_7_Chunk20.size_ok QEC104_71_7_Chunk21.size_ok) (size_combine QEC104_71_7_Chunk22.size_ok QEC104_71_7_Chunk23.size_ok))) (size_combine (size_combine (size_combine QEC104_71_7_Chunk24.size_ok QEC104_71_7_Chunk25.size_ok) (size_combine QEC104_71_7_Chunk26.size_ok QEC104_71_7_Chunk27.size_ok)) (size_combine (size_combine QEC104_71_7_Chunk28.size_ok QEC104_71_7_Chunk29.size_ok) (size_combine QEC104_71_7_Chunk30.size_ok QEC104_71_7_Chunk31.size_ok)))))
  unfold fullTree
  rw [h]
  rfl

theorem fullTree_check : checkTree 104 33 ((1 <<< 33) - 1) synTbl_code fullTree 1 < 2 ^ (33 + 1) := by
  have hmask : ((1 <<< 33) - 1) = synMask := rfl
  rw [hmask]
  have hval : checkTree 104 33 synMask synTbl_code fullTree 1 = 8589928767 :=
    (checkTree_combine (checkTree_combine (checkTree_combine (checkTree_combine (checkTree_combine QEC104_71_7_Chunk00.check_ok QEC104_71_7_Chunk01.check_ok) (checkTree_combine QEC104_71_7_Chunk02.check_ok QEC104_71_7_Chunk03.check_ok)) (checkTree_combine (checkTree_combine QEC104_71_7_Chunk04.check_ok QEC104_71_7_Chunk05.check_ok) (checkTree_combine QEC104_71_7_Chunk06.check_ok QEC104_71_7_Chunk07.check_ok))) (checkTree_combine (checkTree_combine (checkTree_combine QEC104_71_7_Chunk08.check_ok QEC104_71_7_Chunk09.check_ok) (checkTree_combine QEC104_71_7_Chunk10.check_ok QEC104_71_7_Chunk11.check_ok)) (checkTree_combine (checkTree_combine QEC104_71_7_Chunk12.check_ok QEC104_71_7_Chunk13.check_ok) (checkTree_combine QEC104_71_7_Chunk14.check_ok QEC104_71_7_Chunk15.check_ok)))) (checkTree_combine (checkTree_combine (checkTree_combine (checkTree_combine QEC104_71_7_Chunk16.check_ok QEC104_71_7_Chunk17.check_ok) (checkTree_combine QEC104_71_7_Chunk18.check_ok QEC104_71_7_Chunk19.check_ok)) (checkTree_combine (checkTree_combine QEC104_71_7_Chunk20.check_ok QEC104_71_7_Chunk21.check_ok) (checkTree_combine QEC104_71_7_Chunk22.check_ok QEC104_71_7_Chunk23.check_ok))) (checkTree_combine (checkTree_combine (checkTree_combine QEC104_71_7_Chunk24.check_ok QEC104_71_7_Chunk25.check_ok) (checkTree_combine QEC104_71_7_Chunk26.check_ok QEC104_71_7_Chunk27.check_ok)) (checkTree_combine (checkTree_combine QEC104_71_7_Chunk28.check_ok QEC104_71_7_Chunk29.check_ok) (checkTree_combine QEC104_71_7_Chunk30.check_ok QEC104_71_7_Chunk31.check_ok)))))
  rw [hval]
  decide

/-- WORLD RECORD CERTIFICATE: Pure [[104, 71, 7]] Binary Quantum Stabilizer Code.
    100% kernel-verified in Lean 4.36.0 (standard core axioms only). -/
theorem world_record_qec_104_71_7 :
    AllCommute G_code ∧
    LinearIndependentZ2 G_code ∧
    PureDistanceAtLeast7 G_code :=
  ⟨comm_ok, rank_ok,
   pureDistanceAtLeast7_of_btree (by decide) G_code synTbl_code fullTree
     synTbl_ok fullTree_size fullTree_check⟩

end QEC104_71_7_Cert

#print axioms QEC104_71_7_Cert.world_record_qec_104_71_7
#print axioms QECSoundness.neg_ctrl_comm
#print axioms QECSoundness.neg_ctrl_rank
#print axioms QECSoundness.neg_ctrl_dist
