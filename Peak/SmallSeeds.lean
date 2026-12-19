module

public import Peak.Routes

@[expose] public section

namespace Peak
open Barrier

private def flipOp (x w : Nat) := Op.r ⟨x,w,0,0,0,0,0,0⟩

private theorem to120310 : Path 120310 1 120310 :=
  (checked (num 0) (num 120310) (num 1) (num 120310)
    [.d, .d, .d, .d, .d, .d, flipOp 64 2, .d, .d, .d, .d, .d, .d, flipOp 2944 4, .d,
     flipOp 8984 4, .d, .d, flipOp 19592 5, .d, flipOp 59182 5, .d, flipOp 56390 5,
     .d, .d, .d, flipOp 74920 5, .d, flipOp 5894 4, .d, .d, .d, flipOp 39880 5,
     .d, .d, flipOp 35572 5, .d, flipOp 55106 5, .d]
    (by decide +kernel) 0).plain

private theorem to25 : Path 1250 1 25 :=
  (checked (num 0) (num 1250) (num 1) (num 25)
    [.d, .d, .d, .d, .d, .d, .d, .d, .d, flipOp 512 3, .d, .d, flipOp 860 3,
     flipOp 68 2, .d, flipOp 172 3, .d, flipOp 542 3, .d, flipOp 490 3, .d, .d, .d,
     flipOp 752 3, .d, flipOp 514 3, .d, flipOp 830 3, .d, .d, flipOp 152 3, .d,
     flipOp 502 3, .d, .d, flipOp 820 3, .d, flipOp 56 2, .d, .d, .d, flipOp 520 3]
    (by decide +kernel) 0).plain

-- With ceiling 1250 the only exits from these seven vertices are 1, 5 and 52.
private def extra := [125,250,500,521,1000,1042,1250]
private def exponent (x : Nat) := if x < 1000 then 2 else 3

private theorem exits {x y : Nat} (hx : x ∈ extra) (e : Step x y) (hy : y ≤ 1250) :
    y ∈ extra ∨ Path 1250 1 y := by
  have table : ∀ n ∈ extra, 10^(exponent n) ≤ n ∧ n < 10^(exponent n + 1) ∧
      (2*n ≤ 1250 → 2*n ∈ extra) ∧
      (let r := rev (exponent n + 1) n
       r ≤ 1250 → r ∈ extra ∨ r = 1 ∨ r = 5 ∨ r = 52) := by decide +kernel
  obtain ⟨l,u,d,r⟩ := table x hx
  rcases e with rfl|⟨w,lo,hi,rfl⟩
  · exact .inl (d hy)
  rw [uniqueWidth lo hi l u] at hy ⊢
  rcases r hy with h|h|h|h
  · exact .inl h
  · rw [h]; exact .inr (.stop (by decide))
  · rw [h]
    exact .inr (to25.trans (.cons (by decide) (.inl rfl)
      (.cons (by decide) (.inr ⟨1,by decide,by decide,rfl⟩) (.stop (by decide)))))
  · rw [h]
    exact .inr (to25.trans (.cons (by decide) (.inr ⟨1,by decide,by decide,rfl⟩)
      (.stop (by decide))))

private theorem fromExtra {x m : Nat} (p : Path 1250 x m) (hx : x ∈ extra) (hm : m < 100) :
    Path 1250 1 m := by
  induction p with
  | stop =>
    have lower : ∀ n ∈ extra, 100 ≤ n := by decide
    exact False.elim (Nat.not_lt_of_le (lower _ hx) hm)
  | @cons x y z _ e tail ih =>
    have hy : y ≤ 1250 := by cases tail <;> assumption
    rcases exits hx e hy with h|h
    · exact ih h hm
    · exact h.trans tail

/-- At either small projected ceiling, starting at the ceiling gives no
    additional targets below the first full block. -/
theorem smallSeeds (k C m : Nat) (hc : (k=2 ∧ C=1250) ∨ (k=4 ∧ C=120310))
    (hm : m < 10^k) (p : Path C C m) : Path C 1 m := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fromExtra p (by decide) hm
  · exact to120310.trans p

end Peak
