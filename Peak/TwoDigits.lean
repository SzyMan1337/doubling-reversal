module

public import Peak.PairBlocks
public import Peak.Transfer

@[expose] public section

namespace Peak
namespace Pair

-- Small paths for the two odd admissible digits other than 1.
private def revOp (x w : Nat) := Op.r ⟨x,w,0,0,0,0,0,0⟩

private theorem reach5 : Path 9999 1 5 :=
  (checked (num 0) (num 9999) (num 1) (num 5)
    [.d, .d, .d, .d, .d, .d, .d, .d, .d, revOp 512 3, .d, .d, .d, .d, .d, revOp 6880 4, .d,
     revOp 1772 4, .d, revOp 5542 4, .d, .d, revOp 9820 4, .d, revOp 578 3, .d, .d, .d,
     revOp 7000 4, .d, .d, .d, revOp 56 2, .d, .d, .d, revOp 520 3, .d, revOp 50 2]
    (by decide +kernel) 0).plain

private theorem reach7 : Path 9999 1 7 :=
  (checked (num 0) (num 9999) (num 1) (num 7)
    [.d, .d, .d, .d, .d, .d, .d, .d, .d, revOp 512 3, .d, .d, .d, .d, .d, revOp 6880 4, .d,
     revOp 1772 4, .d, revOp 5542 4, .d, .d, revOp 9820 4, .d, revOp 578 3, .d, .d, .d,
     revOp 7000 4]
    (by decide +kernel) 0).plain

private theorem reach505 : Path 999999 1 505 :=
  (checked (num 0) (num 999999) (num 1) (num 505)
    [.d, .d, .d, .d, revOp 16 2, .d, .d, .d, .d, .d, revOp 1952 4, .d, revOp 5182 4, .d,
     revOp 5630 4, .d, revOp 730 3, .d, .d, .d, .d, .d, .d, .d, .d, revOp 9472 4, .d,
     revOp 5498 4, .d, .d, .d, revOp 71560 5, .d, .d, .d, revOp 52136 5, .d, .d, .d,
     revOp 505000 6]
    (by decide +kernel) 0).plain

private theorem reach707 : Path 999999 1 707 :=
  (checked (num 0) (num 999999) (num 1) (num 707)
    [.d, .d, .d, .d, revOp 16 2, .d, .d, .d, .d, .d, .d, .d, revOp 7808 4, .d, .d, .d,
     revOp 64696 5, .d, revOp 139292 6, .d, revOp 585862 6, .d, revOp 537170 6, .d, .d, .d,
     revOp 573880 6, .d, .d, .d, revOp 707000 6]
    (by decide +kernel) 0).plain

private theorem double {M x : Nat} (h : Path M 1 x) (le : 2*x ≤ M) :
    Path M 1 (2*x) :=
  h.trans (.cons h.last (.inl rfl) (.stop le))

private theorem digit (a : Nat) (ha : 1 ≤ a) (la : a ≤ 9) (h3 : (a+a)%3 ≠ 0) :
    Path 9999 1 a ∧ Path 999999 1 (a*101) := by
  have p : Path 9999 1 1 := .stop (by decide)
  have q : Path 999999 1 101 := (small2 0).plain.mono (by decide)
  have cases : a=1 ∨ a=2 ∨ a=4 ∨ a=5 ∨ a=7 ∨ a=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨p,q⟩
  · exact ⟨double p (by decide),double q (by decide)⟩
  · exact ⟨double (double p (by decide)) (by decide),double (double q (by decide)) (by decide)⟩
  · exact ⟨reach5,reach505⟩
  · exact ⟨reach7,reach707⟩
  · exact ⟨double (double (double p (by decide)) (by decide)) (by decide),
      double (double (double q (by decide)) (by decide)) (by decide)⟩

-- The exceptional minimum at j = 4 still fits between the spacing bounds.
private theorem room (j : Nat) (hj : 4 ≤ j) :
    12*10^(2*j)+410 < minimum j ∧ minimum j < 10^(2*j+2) := by
  by_cases e : j=4
  · subst j; decide
  have big : 10000 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
  have := Nat.mul_le_mul_right (10^j) big
  simp only [minimum,show j≠0 by omega,show j≠2 by omega,e,ite_false,peak,
    show 2*j=j+j by omega,Nat.pow_add]
  grind

theorem repeated (k j a : Nat) (hk : 6 ≤ k) (even : k%2=0) (hj : 1 ≤ j)
    (lt : j < k) (ha : 1 ≤ a) (la : a≤9) (h3 : (a+a)%3 ≠ 0) (ej : j%2=0) :
    Path (peak k) 1 ((a*10^j+a)*(10^k+1)) ↔ 2*j < k := by
  have sm := Nat.lt_of_lt_of_le (bounds j a a hj ha la la).2
    (Nat.pow_le_pow_right (by decide : 0<10) lt)
  have e : a*10^j+a = a*(10^j+1) := by rw [Nat.mul_add,Nat.mul_one]
  rw [e] at sm ⊢
  constructor
  · intro p
    have d : 10 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
    have hp := projectPeak k _ hk sm p
    have h := (blockLower j a _ hj (by omega) hp).2
    apply Nat.lt_of_not_ge
    intro le
    have lim := Nat.pow_le_pow_right (by decide : 0<10) le
    have := (room j (by omega)).1
    unfold factor at h
    omega
  · intro h
    obtain ⟨p,q⟩ := digit a ha la h3
    by_cases small : j=2
    · subst j
      have lim : 10^6 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
      exact transfer hk even q (by omega)
    have large : 4 ≤ j := by omega
    have lim : 10^4 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) large
    have p' := p.scale hj (by omega)
    rw [Nat.one_mul] at p'
    obtain ⟨xs,w,l⟩ := (classification j (minimum j)).mpr ⟨ej,Nat.le_refl _⟩
    have cap : 9999*(10^j+1) ≤ minimum j := by
      by_cases e4 : j=4
      · subst j; decide
      simp only [minimum,show j≠0 by omega,show j≠2 by omega,e4,ite_false,peak]
      exact Nat.mul_le_mul_right _ (by omega)
    have path := (Path.ofWalk w l).trans (p'.mono cap)
    exact transfer hk even path (Nat.lt_of_lt_of_le (room j large).2
      (Nat.pow_le_pow_right (by decide) (by omega)))

end Pair

/-- At the single-block optimum, two equal digits require more than twice their
    separation. Unequal digits require one extra place only in the four exceptional
    pairs. Either orientation gives the same answer. -/
theorem twoDigits (k j a b m : Nat) (hk : 6 ≤ k) (even : k%2=0) (hj : 1 ≤ j)
    (lt : j < k) (ha : 1 ≤ a) (hab : a≤b) (hb : b≤9) (h3 : (a+b)%3 ≠ 0)
    (h11 : a+b=11 → j%2=1) (same : a=b → j%2=0)
    (hm : m=a*10^j+b ∨ m=b*10^j+a) :
    Path (peak k) 1 (m*(10^k+1)) ↔ (a=b → 2*j<k) ∧ (Pair.special a b → j+1<k) := by
  rcases Nat.eq_or_lt_of_le hab with rfl|ne
  · have eq : m=a*10^j+a := hm.elim id id
    have ns : ¬ Pair.special a a := by unfold Pair.special; omega
    rw [eq,Pair.repeated k j a hk even hj lt ha hb h3 (same rfl)]
    exact ⟨fun h => ⟨fun _ => h,fun hs => (ns hs).elim⟩,fun h => h.1 rfl⟩
  constructor
  · intro p
    refine ⟨by omega,?_⟩
    intro bad
    apply Nat.lt_of_not_ge
    intro le
    rcases hm with rfl|rfl
    · exact pairBlocked k j a b hk (by omega) bad p
    · exact pairBlockedRev k j a b hk (by omega) bad p
  · rintro ⟨_,good⟩
    have cap : 10*10^k*(10^k+1) ≤ peak k := Nat.mul_le_mul_right _ (by omega)
    apply (upper k hk even).trans
    rcases hm with rfl|rfl
    · exact (pair k j a b hk even hj lt ha ne hb h3 h11 good).mono cap
    · exact (pairRev k j a b hk even hj lt ha ne hb h3 h11 good).mono cap

end Peak
