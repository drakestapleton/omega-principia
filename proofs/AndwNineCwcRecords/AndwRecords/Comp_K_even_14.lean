import AndwRecords.ProductPartitionCore

namespace AndwRecords
open AndwRecords.TrieDSL

/-! Component partition `K_even_14`: J(14, 2), 13 classes, sizes [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7].
    Origin: 1-factorization / edge-coloring of K_14. -/

def trie_K_even_14 : BitTrie :=
  (N (N (N (N (N (N (N (N (N (N (N (N (N E (N E C13)) (N (N E C12) (N C6 E))) (N (N (N E C11) (N C12 E)) (N (N C5 E) E))) (N (N (N (N E C10) (N C5 E)) (N (N C11 E) E)) (N (N (N C4 E) E) E))) (N (N (N (N (N E C9) (N C11 E)) (N (N C4 E) E)) (N (N (N C10 E) E) E)) (N (N (N (N C3 E) E) E) E))) (N (N (N (N (N (N E C8) (N C4 E)) (N (N C10 E) E)) (N (N (N C3 E) E) E)) (N (N (N (N C9 E) E) E) E)) (N (N (N (N (N C2 E) E) E) E) E))) (N (N (N (N (N (N (N E C7) (N C10 E)) (N (N C3 E) E)) (N (N (N C9 E) E) E)) (N (N (N (N C2 E) E) E) E)) (N (N (N (N (N C8 E) E) E) E) E)) (N (N (N (N (N (N C1 E) E) E) E) E) E))) (N (N (N (N (N (N (N (N E C6) (N C3 E)) (N (N C9 E) E)) (N (N (N C2 E) E) E)) (N (N (N (N C8 E) E) E) E)) (N (N (N (N (N C1 E) E) E) E) E)) (N (N (N (N (N (N C7 E) E) E) E) E) E)) (N (N (N (N (N (N (N C13 E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N E C5) (N C9 E)) (N (N C2 E) E)) (N (N (N C8 E) E) E)) (N (N (N (N C1 E) E) E) E)) (N (N (N (N (N C7 E) E) E) E) E)) (N (N (N (N (N (N C13 E) E) E) E) E) E)) (N (N (N (N (N (N (N C6 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C12 E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N E C4) (N C2 E)) (N (N C8 E) E)) (N (N (N C1 E) E) E)) (N (N (N (N C7 E) E) E) E)) (N (N (N (N (N C13 E) E) E) E) E)) (N (N (N (N (N (N C6 E) E) E) E) E) E)) (N (N (N (N (N (N (N C12 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C5 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C11 E) E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N (N E C3) (N C8 E)) (N (N C1 E) E)) (N (N (N C7 E) E) E)) (N (N (N (N C13 E) E) E) E)) (N (N (N (N (N C6 E) E) E) E) E)) (N (N (N (N (N (N C12 E) E) E) E) E) E)) (N (N (N (N (N (N (N C5 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C11 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C4 E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N C10 E) E) E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N (N (N E C2) (N C1 E)) (N (N C7 E) E)) (N (N (N C13 E) E) E)) (N (N (N (N C6 E) E) E) E)) (N (N (N (N (N C12 E) E) E) E) E)) (N (N (N (N (N (N C5 E) E) E) E) E) E)) (N (N (N (N (N (N (N C11 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C4 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C10 E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N C3 E) E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N (N C9 E) E) E) E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N (N (N (N E C1) (N C7 E)) (N (N C13 E) E)) (N (N (N C6 E) E) E)) (N (N (N (N C12 E) E) E) E)) (N (N (N (N (N C5 E) E) E) E) E)) (N (N (N (N (N (N C11 E) E) E) E) E) E)) (N (N (N (N (N (N (N C4 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C10 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C3 E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N C9 E) E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N (N C2 E) E) E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N (N (N C8 E) E) E) E) E) E) E) E) E) E) E) E)))

theorem comp_K_even_14_weight : checkWeight 14 2 trie_K_even_14 = true := rfl

theorem comp_K_even_14_dist2 : checkDist2 trie_K_even_14 = true := rfl

theorem comp_K_even_14_counts :
    (List.range 13).map (fun i => countColor (i + 1) trie_K_even_14) = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] := rfl

def part_K_even_14 : CodePartition 14 2 [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] :=
  partitionOfBitTrie 14 2 13 trie_K_even_14 [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
    comp_K_even_14_weight comp_K_even_14_dist2 comp_K_even_14_counts

end AndwRecords
