module

public import Std

@[expose] public section

/-!
# Exact peaks for doubling and decimal reversal

Start at 1. At each step double the number or reverse its decimal digits,
dropping any leading zeroes of the result. How small can the largest visited
integer be on a path to 10^k + 1? The theorem characterizes every feasible
inclusive bound M. There is no restriction on the number of moves.
-/

namespace Barrier

/-- Reverse the low w decimal digits, including any padding within that width.
For instance, rev 3 120 = 21 and rev 3 12 = 210. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, n => n%10 * 10^w + rev w (n/10)

/-- A legal move doubles x or reverses its ordinary decimal expansion.
The inequalities force the unique actual width w+1 for any positive input. -/
def Step (x y : Nat) : Prop :=
  y = 2*x ∨ ∃ w, 10^w ≤ x ∧ x < 10^(w+1) ∧ y = rev (w+1) x

/-- Walk x xs z records the successive values after x on a finite path ending
at z. The empty path ends at its starting point. -/
def Walk (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z
  | y :: ys, z => Step x y ∧ Walk y ys z

end Barrier

/-- Odd exponents are impossible. For each even exponent the displayed
threshold is necessary and sufficient, counting both endpoints. -/
theorem Peak.minimum_peak (k M : Nat) :
    (∃ xs : List Nat, Barrier.Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k % 2 = 0 ∧
      (if k = 0 then 2 else if k = 2 then 126250 else if k = 4 then 1203220310
       else (12*10^k+410)*(10^k+1)) ≤ M := by
  sorry

namespace Barrier

/-- Feasible n M means some finite path to n stays within the inclusive cap M. -/
def Feasible (n M : Nat) := ∃ xs : List Nat, Walk 1 xs n ∧ ∀ u ∈ (1::xs), u ≤ M

end Barrier

/-- A sharp lower bound for every repeated block. Equality is characterized
    by a single ordinary search on the multiplier, including widths 2 and 4. -/
theorem Peak.block_threshold (k m : Nat) (hk : 1 ≤ k) (hm : m < 10^k) :
    let C := if k=2 then 1250 else if k=4 then 120310 else 12*10^k+410
    let P := 10^k+1
    (∀ M, Barrier.Feasible (m*P) M → k%2=0 ∧ C*P ≤ M) ∧
    ((∀ M, Barrier.Feasible (m*P) M ↔ C*P ≤ M) ↔ k%2=0 ∧ Barrier.Feasible m C) := by
  sorry

/-- Unbounded reachability of m is equivalent to exact peaks for all
    sufficiently large even widths. -/
theorem Peak.eventual_peak (m : Nat) :
    (∃ xs, Barrier.Walk 1 xs m) ↔
    ∃ K : Nat, ∀ k ≥ K, k%2=0 → ∀ M,
      (Barrier.Feasible (m*(10^k+1)) M ↔ (12*10^k+410)*(10^k+1) ≤ M) := by
  sorry

/-- Two nonzero digits with the second at the units place, in either order. -/
theorem Peak.two_digit_threshold (k j a b m : Nat) (hk : 6 ≤ k) (even : k%2=0)
    (hj : 1 ≤ j) (lt : j < k) (ha : 1 ≤ a) (hab : a≤b) (hb : b≤9)
    (h3 : (a+b)%3 ≠ 0) (h11 : a+b=11 → j%2=1) (same : a=b → j%2=0)
    (hm : m=a*10^j+b ∨ m=b*10^j+a) :
    Barrier.Feasible (m*(10^k+1)) ((12*10^k+410)*(10^k+1)) ↔
      (a=b → 2*j<k) ∧
      ((a=3 ∧ b=7) ∨ (a=5 ∧ b=9) ∨ (a=6 ∧ b=7) ∨ (a=7 ∧ b=9) → j+1<k) := by
  sorry

/-- Two nested repetitions give a reachable counterexample with an exact peak. -/
theorem Peak.counterexample (M : Nat) :
    Barrier.Feasible 10001010001 M ↔ 16104974776610 ≤ M := by
  sorry
