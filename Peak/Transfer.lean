module

public import Peak.Exact
public import Peak.Projection
public import Peak.Seeds

@[expose] public section

namespace Peak
open Barrier

/-- The multiplier of the ordinary peak. -/
def factor (k : Nat) := 12*10^k + 410

private theorem halfSeed (t : Nat) (even : t%2=0) :
    Path (10*10^(6+t)) 1 (6*10^(6+t)+205) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => exact (Seeds.base6 0).plain
    | 1 => omega
    | 2 => exact (Seeds.base8 0).plain
    | 3 => omega
    | t+4 =>
      have le := Nat.pow_le_pow_right (by decide : 0<10) (show 6+t≤6+(t+4) by omega)
      apply ((ih t (by omega) (by omega)).mono (Nat.mul_le_mul_left 10 le)).trans
      apply (Seeds.shift t).plain.cast <;> simp only [Q.atN,Nat.pow_add,zp t] <;> grind

/-- We can reach the starting vertex of the smaller graph directly from 1. -/
theorem reachFactor (k : Nat) (hk : 6 ≤ k) (even : k%2=0) :
    Path (factor k) 1 (factor k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold factor
  exact ((halfSeed t (by omega)).mono (by omega)).trans
    (.cons (by omega) (.inl (by omega)) (.stop (Nat.le_refl _)))

private theorem hit {x y M : Nat} {xs : List Nat} (w : Walk x xs y)
    (cap : ∀ u ∈ x::xs, u ≤ M) (high : ∃ u ∈ x::xs, M ≤ u) : Path M x M := by
  obtain ⟨u,hu,ge⟩ := high
  have eq := Nat.le_antisymm (cap _ hu) ge
  subst u
  induction xs generalizing x with
  | nil => simp at hu; rw [←hu]; exact .stop (Nat.le_refl _)
  | cons y ys ih =>
    rcases List.mem_cons.mp hu with rfl|tail
    · exact .stop (Nat.le_refl _)
    · obtain ⟨e,p⟩ := w
      exact .cons (cap _ (by simp)) e (ih p (fun u h => cap u (List.mem_cons_of_mem _ h)) tail)

/-- The normalized optimum, including the two exceptional positive widths. -/
def limit (k : Nat) := if k=2 then 1250 else if k=4 then 120310 else factor k

theorem limitLarge {k : Nat} (hk : 6 ≤ k) : limit k = factor k := by
  simp [limit,show k≠2 by omega,show k≠4 by omega]

theorem limitSmall {k : Nat} (hk : 2 ≤ k) (even : k%2=0) (sm : k<6) :
    (k=2 ∧ limit k=1250) ∨ (k=4 ∧ limit k=120310) := by
  rcases (show k=2 ∨ k=4 by omega) with rfl|rfl <;> decide

theorem limitBounds {k : Nat} (hk : 2 ≤ k) : 1 ≤ limit k ∧ limit k ≤ 13*10^k := by
  by_cases big : 6 ≤ k
  · have size : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) (show 3≤k by omega)
    rw [limitLarge big]; unfold factor; omega
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem normalized {k : Nat} (hk : 1 ≤ k) : minimum k = limit k * (10^k+1) := by
  by_cases two : k=2
  · subst k; decide
  by_cases four : k=4
  · subst k; decide
  simp [minimum,limit,show k≠0 by omega,two,four,peak,factor]

theorem attain (k : Nat) (hk : 2 ≤ k) (even : k%2=0) :
    Path (limit k*(10^k+1)) 1 (10^k+1) := by
  obtain ⟨xs,w,l⟩ := (classification k (minimum k)).mpr ⟨even,Nat.le_refl _⟩
  rw [←normalized (by omega)]
  exact Path.ofWalk w l

theorem atPeak (k : Nat) (hk : 2 ≤ k) (even : k%2=0) :
    Path (limit k*(10^k+1)) 1 (limit k*(10^k+1)) := by
  obtain ⟨xs,w,l⟩ := (attain k hk even).walk
  apply hit w l
  apply Classical.byContradiction
  intro small
  have lt (u) (hu : u ∈ 1::xs) := Nat.lt_of_not_ge (fun ge => small ⟨u,hu,ge⟩)
  have := lt 1 (by simp)
  have h := ((classification k (limit k*(10^k+1)-1)).mp
    ⟨xs,w,fun u hu => Nat.le_sub_one_of_lt (lt u hu)⟩).2
  rw [normalized (by omega)] at h
  omega

private theorem early (k a : Nat) (hk : 2 ≤ k) (even : k%2=0) (ha : a < 10^k) :
    ∀ x, Gate (10^k) x → 2*x < limit k*(10^k+1) →
      Reject (limit k*(10^k+1)+1) (a*(10^k+1)) x := by
  by_cases big : 6 ≤ k
  · rw [limitLarge big]; exact smallerGates k ha big even
  rcases (show k=2 ∨ k=4 by omega) with rfl|rfl
  · exact excludedInclusive table2 (by decide) 0 (by decide) (by decide) (blockFits ha)
  · exact excludedInclusive table4 (by decide) 0 (by decide) (by decide) (blockFits ha)

/-- Project the path after its last critical doubling. -/
theorem criterion (k a : Nat) (hk : 2 ≤ k) (ha : a < 10^k) :
    Path (limit k*(10^k+1)) 1 (a*(10^k+1)) ↔ k%2=0 ∧ Trace (10^k+1) (limit k) (limit k) a := by
  constructor
  · intro h
    have even := (blockLower k a _ (by omega) ha h).1
    have low : limit k*(10^k+1) < 20*(10^k*10^k) := by
      have size : 100 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
      have := Nat.mul_le_mul_right (10^k) size
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (limitBounds hk).2)
      grind
    have bound := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (limit k)) (Nat.succ_pos (10^k))
    obtain ⟨q,g,b,nr,t⟩ := lastGateTrace k a _ _ (by omega) ha low bound h
    have eq : 2*q=limit k := by
      apply Nat.le_antisymm b
      apply Nat.le_of_not_gt
      intro lt
      apply nr
      apply early k a hk even ha _ g
      rw [←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right lt (Nat.succ_pos _)
    exact ⟨even,eq ▸ t⟩
  · rintro ⟨even,t⟩
    exact (atPeak k hk even).trans t.scaled

theorem projectPeak (k a : Nat) (hk : 6 ≤ k) (ha : a < 10^k)
    (h : Path (peak k) 1 (a*(10^k+1))) : Path (factor k) 1 a := by
  have c := criterion k a (by omega) ha
  rw [limitLarge hk] at c
  obtain ⟨even,t⟩ := c.mp h
  exact (reachFactor k hk even).trans t.plain

theorem Path.scale {k M x y : Nat} (h : Path M x y) (hk : 1 ≤ k) (small : M < 10^k) :
    Path (M*(10^k+1)) (x*(10^k+1)) (y*(10^k+1)) := by
  induction h with
  | stop hx => exact .stop (Nat.mul_le_mul_right _ hx)
  | @cons x y z hx e _ ih =>
    refine .cons (Nat.mul_le_mul_right _ hx) ?_ ih
    rcases e with rfl|⟨d,l,u,rfl⟩
    · exact .inl (Nat.mul_assoc ..)
    · exact liftRev hk (by unfold Good; rw [Nat.div_eq_of_lt (by omega : x < 10^k)]; omega) l u

theorem Path.last {M x y : Nat} (h : Path M x y) : y ≤ M := by
  induction h with
  | stop hx => exact hx
  | cons _ _ _ ih => exact ih

theorem sharp {k a : Nat} (hk : 6 ≤ k) (ha : a < 10^k)
    (h : Path (peak k) 1 (a*(10^k+1))) (M : Nat) :
    Path M 1 (a*(10^k+1)) ↔ peak k ≤ M := by
  refine ⟨fun path => ?_,h.mono⟩
  simpa [minimum,show k≠0 by omega,show k≠2 by omega,show k≠4 by omega]
    using (blockLower k a M (by omega) ha path).2

/-- Only a forward witness is required for transfer. -/
theorem transfer {k a L : Nat} (hk : 6 ≤ k) (even : k%2=0)
    (p : Path L 1 a) (small : L < 10^k) : Path (peak k) 1 (a*(10^k+1)) := by
  have t := p.scale (k:=k) (by omega) small
  rw [Nat.one_mul] at t
  exact (upper k hk even).trans (t.mono (Nat.mul_le_mul_right _ (by omega)))

/-- Once a block attains the optimal peak, it does so at all larger even widths. -/
theorem persists {k a r : Nat} (hk : 6 ≤ k) (ha : a < 10^k)
    (h : Path (peak k) 1 (a*(10^k+1))) (lt : k < r) (even : r%2=0) :
    Path (peak r) 1 (a*(10^r+1)) := by
  have e := (blockLower k a _ (by omega) ha h).1
  have size : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) (show 3 ≤ k by omega)
  have room := Nat.pow_le_pow_right (by decide : 0<10) (show k+2 ≤ r by omega)
  rw [Nat.pow_add] at room
  exact transfer (by omega) even (projectPeak k a hk ha h) (by unfold factor; omega)

private theorem bounded {x y : Nat} {xs : List Nat} (w : Walk x xs y) :
    ∃ L, Path L x y := by
  induction xs generalizing x with
  | nil => rw [show x=y from w]; exact ⟨y,.stop (Nat.le_refl _)⟩
  | cons z zs ih =>
    obtain ⟨e,p⟩ := w
    obtain ⟨L,h⟩ := ih p
    exact ⟨max x L,.cons (by omega) e (h.mono (by omega))⟩

/-- For every fixed multiplier, ordinary reachability is equivalent to
    attaining the exact peak at every sufficiently large even width. -/
theorem eventual (a : Nat) :
    (∃ xs, Walk 1 xs a) ↔
    ∃ K : Nat, ∀ k ≥ K, k%2=0 → ∀ M, (Path M 1 (a*(10^k+1)) ↔ peak k ≤ M) := by
  have grow (n : Nat) : n < 10^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  constructor
  · rintro ⟨xs,w⟩
    obtain ⟨L,p⟩ := bounded w
    refine ⟨L+6,?_⟩
    intro k hk even
    have sm : L < 10^k := Nat.lt_trans (by omega) (grow k)
    exact sharp (by omega) (Nat.lt_of_le_of_lt p.last sm) (transfer (by omega) even p sm)
  · rintro ⟨K,h⟩
    let k := 2*(K+a+3)
    have big : a < 10^k := Nat.lt_trans (by unfold k; omega) (grow k)
    have p := (h k (by unfold k; omega) (by unfold k; omega) (peak k)).mpr (Nat.le_refl _)
    obtain ⟨xs,w,_⟩ := (projectPeak k a (by unfold k; omega) big p).walk
    exact ⟨xs,w⟩

end Peak
