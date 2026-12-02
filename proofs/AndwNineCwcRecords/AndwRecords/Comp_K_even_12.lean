import AndwRecords.ProductPartitionCore

namespace AndwRecords
open AndwRecords.TrieDSL

/-! Component partition `K_even_12`: J(12, 2), 11 classes, sizes [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6].
    Origin: 1-factorization / edge-coloring of K_12. -/

def trie_K_even_12 : BitTrie :=
  (N (N (N (N (N (N (N (N (N (N (N E (N E C11)) (N (N E C10) (N C5 E))) (N (N (N E C9) (N C10 E)) (N (N C4 E) E))) (N (N (N (N E C8) (N C4 E)) (N (N C9 E) E)) (N (N (N C3 E) E) E))) (N (N (N (N (N E C7) (N C9 E)) (N (N C3 E) E)) (N (N (N C8 E) E) E)) (N (N (N (N C2 E) E) E) E))) (N (N (N (N (N (N E C6) (N C3 E)) (N (N C8 E) E)) (N (N (N C2 E) E) E)) (N (N (N (N C7 E) E) E) E)) (N (N (N (N (N C1 E) E) E) E) E))) (N (N (N (N (N (N (N E C5) (N C8 E)) (N (N C2 E) E)) (N (N (N C7 E) E) E)) (N (N (N (N C1 E) E) E) E)) (N (N (N (N (N C6 E) E) E) E) E)) (N (N (N (N (N (N C11 E) E) E) E) E) E))) (N (N (N (N (N (N (N (N E C4) (N C2 E)) (N (N C7 E) E)) (N (N (N C1 E) E) E)) (N (N (N (N C6 E) E) E) E)) (N (N (N (N (N C11 E) E) E) E) E)) (N (N (N (N (N (N C5 E) E) E) E) E) E)) (N (N (N (N (N (N (N C10 E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N E C3) (N C7 E)) (N (N C1 E) E)) (N (N (N C6 E) E) E)) (N (N (N (N C11 E) E) E) E)) (N (N (N (N (N C5 E) E) E) E) E)) (N (N (N (N (N (N C10 E) E) E) E) E) E)) (N (N (N (N (N (N (N C4 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C9 E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N E C2) (N C1 E)) (N (N C6 E) E)) (N (N (N C11 E) E) E)) (N (N (N (N C5 E) E) E) E)) (N (N (N (N (N C10 E) E) E) E) E)) (N (N (N (N (N (N C4 E) E) E) E) E) E)) (N (N (N (N (N (N (N C9 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C3 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C8 E) E) E) E) E) E) E) E) E))) (N (N (N (N (N (N (N (N (N (N (N E C1) (N C6 E)) (N (N C11 E) E)) (N (N (N C5 E) E) E)) (N (N (N (N C10 E) E) E) E)) (N (N (N (N (N C4 E) E) E) E) E)) (N (N (N (N (N (N C9 E) E) E) E) E) E)) (N (N (N (N (N (N (N C3 E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N C8 E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N C2 E) E) E) E) E) E) E) E) E)) (N (N (N (N (N (N (N (N (N (N C7 E) E) E) E) E) E) E) E) E) E)))

theorem comp_K_even_12_weight : checkWeight 12 2 trie_K_even_12 = true := rfl

theorem comp_K_even_12_dist2 : checkDist2 trie_K_even_12 = true := rfl

theorem comp_K_even_12_counts :
    (List.range 11).map (fun i => countColor (i + 1) trie_K_even_12) = [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] := rfl

def part_K_even_12 : CodePartition 12 2 [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] :=
  partitionOfBitTrie 12 2 11 trie_K_even_12 [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
    comp_K_even_12_weight comp_K_even_12_dist2 comp_K_even_12_counts

end AndwRecords
