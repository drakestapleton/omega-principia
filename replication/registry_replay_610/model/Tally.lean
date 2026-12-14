import Std
namespace Tally
def pct (n k : Nat) := (k * 10000 + n/2) / n

theorem command_size (n : Nat) (h : n ≤ 780) : n * 672 + 4 ≤ 524288 := by omega

theorem append (n : Nat) : (n+1) * 672 + 4 = n * 672 + 4 + 672 := by omega

theorem accounted (n c a b d e f g h : Nat)
    (total : c+a+b+d+e+f+g+h=n) :
    (a+f+h)+(b+d+e)+(c+g)=n := by omega

theorem active : (172+28+18 : Nat)=218 ∧ pct 614 218=3550 ∧
    pct 614 103=1678 ∧ pct 614 293=4772 := by decide

theorem roundoff : (pct 614 279=4544 ∧ pct 614 172=2801 ∧ pct 614 57=928 ∧
    pct 614 24=391 ∧ pct 614 22=358 ∧ pct 614 28=456 ∧ pct 614 14=228 ∧
    pct 614 18=293) := by decide

theorem neg_ctrl : pct 614 218 ≠ 3498 := by decide

#print axioms command_size
#print axioms append
#print axioms accounted
#print axioms active
#print axioms roundoff
#print axioms neg_ctrl
end Tally
