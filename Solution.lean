module

public import Peak.Lift
public import Peak.NestedSix
public import Peak.TwoDigits

@[expose] public section

/-- The complete threshold classification, with the three small cases expanded. -/
theorem Peak.minimum_peak (k M : Nat) :
    (∃ xs : List Nat, Barrier.Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k % 2 = 0 ∧
      (if k = 0 then 2 else if k = 2 then 126250 else if k = 4 then 1203220310
       else (12*10^k+410)*(10^k+1)) ≤ M := by
  exact Peak.classification k M

namespace Barrier

/-- Feasible n M means some finite path to n stays within the inclusive cap M. -/
def Feasible (n M : Nat) := ∃ xs : List Nat, Walk 1 xs n ∧ ∀ u ∈ (1::xs), u ≤ M

end Barrier

private theorem feasible_iff (n M : Nat) : Barrier.Feasible n M ↔ Peak.Path M 1 n :=
  ⟨fun ⟨_,w,l⟩ => Peak.Path.ofWalk w l,Peak.Path.walk⟩

/-- A sharp lower bound for every repeated block. Equality is characterized
    by a single ordinary search on the multiplier, including widths 2 and 4. -/
theorem Peak.block_threshold (k m : Nat) (hk : 1 ≤ k) (hm : m < 10^k) :
    let C := if k=2 then 1250 else if k=4 then 120310 else 12*10^k+410
    let P := 10^k+1
    (∀ M, Barrier.Feasible (m*P) M → k%2=0 ∧ C*P ≤ M) ∧
    ((∀ M, Barrier.Feasible (m*P) M ↔ C*P ≤ M) ↔ k%2=0 ∧ Barrier.Feasible m C) := by
  change (∀ M, Barrier.Feasible (m*(10^k+1)) M → k%2=0 ∧ limit k*(10^k+1) ≤ M) ∧
    ((∀ M, Barrier.Feasible (m*(10^k+1)) M ↔ limit k*(10^k+1) ≤ M) ↔
      k%2=0 ∧ Barrier.Feasible m (limit k))
  simp only [feasible_iff,←normalized hk]
  exact ⟨fun M => blockLower k m M hk hm,thresholds k m hk hm⟩

/-- Unbounded reachability of m is equivalent to exact peaks for all
    sufficiently large even widths. -/
theorem Peak.eventual_peak (m : Nat) :
    (∃ xs, Barrier.Walk 1 xs m) ↔
    ∃ K : Nat, ∀ k ≥ K, k%2=0 → ∀ M,
      (Barrier.Feasible (m*(10^k+1)) M ↔ (12*10^k+410)*(10^k+1) ≤ M) := by
  simp only [feasible_iff]
  exact eventual m

/-- Two nonzero digits with the second at the units place, in either order. -/
theorem Peak.two_digit_threshold (k j a b m : Nat) (hk : 6 ≤ k) (even : k%2=0)
    (hj : 1 ≤ j) (lt : j < k) (ha : 1 ≤ a) (hab : a≤b) (hb : b≤9)
    (h3 : (a+b)%3 ≠ 0) (h11 : a+b=11 → j%2=1) (same : a=b → j%2=0)
    (hm : m=a*10^j+b ∨ m=b*10^j+a) :
    Barrier.Feasible (m*(10^k+1)) ((12*10^k+410)*(10^k+1)) ↔
      (a=b → 2*j<k) ∧
      ((a=3 ∧ b=7) ∨ (a=5 ∧ b=9) ∨ (a=6 ∧ b=7) ∨ (a=7 ∧ b=9) → j+1<k) := by
  rw [feasible_iff]
  exact twoDigits k j a b m hk even hj lt ha hab hb h3 h11 same hm

/-- Two nested repetitions give a reachable counterexample with an exact peak. -/
theorem Peak.counterexample (M : Nat) :
    Barrier.Feasible 10001010001 M ↔ 16104974776610 ≤ M := by
  rw [feasible_iff]
  exact ⟨NestedSix.lowerBound M,NestedSix.upperBound.mono⟩
