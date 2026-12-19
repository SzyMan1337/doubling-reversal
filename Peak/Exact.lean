module

public import Peak.Upper
public import Peak.Tables

@[expose] public section

open Barrier
namespace Peak

theorem below (B : Nat) (h : 1000 ≤ B) :
    (12*B+410)*(B+1) ≤ 20*(B*B) := by
  have hh := Nat.mul_le_mul_right B h
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one]
  grind

theorem obstruction (k N : Nat) {a : Nat} (hk : 1 ≤ k) (ha : a < 10^k)
    (bound : N ≤ 20*(10^k*10^k))
    (cuts : ∀ x, Gate (10^k) x → 2*x < N → Reject N (a*(10^k+1)) x)
    (xs : List Nat) (w : Walk 1 xs (a*(10^k+1))) : ∃ u ∈ (1::xs), N ≤ u := by
  apply Classical.byContradiction
  intro small
  have l : Low N 1 xs := fun u hu => Nat.lt_of_not_ge (fun ge => small ⟨u,hu,ge⟩)
  have gate := gate_or_peak k a hk ha xs w
  rcases gate with g|⟨u,hu,high⟩
  · exact noGate w l cuts (fun _ _ h => h) g
  · exact small ⟨u,hu,Nat.le_trans bound high⟩

theorem blockFits {a B : Nat} (h : a < B) : a*(B+1) ≤ B*B := by
  have := Nat.mul_le_mul_right B h
  rw [Nat.succ_mul] at this
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem smallerGates (k : Nat) {a : Nat} (ha : a < 10^k) (lo : 6 ≤ k) (even : k%2=0) :
    ∀ x, Gate (10^k) x → 2*x < peak k → Reject (peak k+1) (a*(10^k+1)) x := by
  have ten : 10^k % 10=0 := by
    cases k with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  have eq : peak k = capAt (10^k) 21 := by
    unfold peak capAt
    rw [show (6*10^k-5+10*21)*2=12*10^k+410 by omega]
  rw [eq]
  by_cases h : k=6
  · subst k; exact excludedInclusive table6 (by decide) 0 (by decide) ten (blockFits ha)
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤k by omega)
    exact excludedInclusive table8 (by decide) t (by rw [Nat.pow_add,zp t]; grind) ten (blockFits ha)

theorem lower (k : Nat) {a : Nat} (ha : a < 10^k) (lo : 6 ≤ k) (even : k%2=0) (xs : List Nat)
    (w : Walk 1 xs (a*(10^k+1))) : ∃ u ∈ (1::xs), peak k ≤ u := by
  have size : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) (show 3 ≤ k by omega)
  exact obstruction k _ (by omega) ha (below _ size)
    (fun x g h => (smallerGates k ha lo even x g h).weaken) xs w

/-- An inclusive cap permits reaching 10^k+1 exactly when it is at least
    the claimed minimum. The list records all values after the initial 1. -/
theorem exact_peak (k : Nat) (lo : 6 ≤ k) (even : k%2=0) (M : Nat) :
    (∃ xs : List Nat, Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    (12*10^k+410)*(10^k+1) ≤ M := by
  constructor
  · rintro ⟨xs,w,l⟩
    obtain ⟨u,hu,ge⟩ := lower k (a:=1) (by have := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ k by omega); omega) lo even xs (by simpa using w)
    exact Nat.le_trans ge (l u hu)
  · intro h
    exact ((upper k lo even).mono h).walk


-- Multiplication by 10 compensates for the alternating sign under reversal.
theorem revMod (w x : Nat) (fit : x < 10^w) :
    (rev w x * 10) % 11 = (x*10^w)%11 := by
  induction w generalizing x with
  | zero =>
    have : x=0 := by omega
    simp [rev,this]
  | succ w ih =>
    rw [Nat.pow_succ] at fit
    have ih' := ih (x/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit)
    have E : x*10^(w+1) = x%10 * 10^w * 10 + (x/10*10^w)*100 := by
      conv => lhs; lhs; rw [← Nat.mod_add_div x 10]
      rw [Nat.pow_succ]; grind
    rw [rev,Nat.add_mul,E,Nat.add_mod,ih',Nat.add_mod (x%10*10^w*10) (_*100),
      Nat.mul_mod _ 100,show 100%11=1 by decide,Nat.mul_one,Nat.mod_mod]

theorem preserve {x y : Nat} {xs : List Nat} (w : Walk x xs y) (hy : 11 ∣ y) : 11 ∣ x := by
  induction xs generalizing x with
  | nil => rw [show x=y from w]; exact hy
  | cons a xs ih =>
    obtain ⟨step,tail⟩ := w
    have ha := ih tail
    rcases step with rfl|⟨d,_,hi,rfl⟩
    · exact (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left ha
    · apply ((show Nat.Coprime 11 10 by decide).pow_right (d+1)).dvd_of_dvd_mul_right
      rw [Nat.dvd_iff_mod_eq_zero,←revMod _ _ hi]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ha 10)

theorem oddDivisor (k : Nat) (odd : k%2=1) : 11 ∣ 10^k+1 := by
  have e : ∀ i : Nat, 10^(2*i)%11=1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  have h : 11 ∣ 10^k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show k=2*(k/2)+1 by omega,Nat.pow_succ,
      Nat.add_mod,Nat.mul_mod,e]
  exact h

theorem oddImpossible (k : Nat) (odd : k%2=1) (xs : List Nat) :
    ¬ Walk 1 xs (10^k+1) := by
  intro w
  have h := oddDivisor k odd
  exact (by decide : ¬ 11 ∣ 1) (preserve w h)

def minimum (k : Nat) := if k=0 then 2 else if k=2 then 126250 else
  if k=4 then 1203220310 else peak k

/-- The same lower bound holds for every block, without a reachability hypothesis. -/
theorem blockLower (k a M : Nat) (hk : 1 ≤ k) (ha : a < 10^k)
    (w : Path M 1 (a*(10^k+1))) : k%2=0 ∧ minimum k ≤ M := by
  obtain ⟨xs,path,cap⟩ := w.walk
  have even : k%2=0 := by
    apply Classical.byContradiction
    intro odd
    exact (by decide : ¬ 11 ∣ 1) (preserve path
      (Nat.dvd_mul_left_of_dvd (oddDivisor k (by omega)) a))
  refine ⟨even,?_⟩
  by_cases large : 6 ≤ k
  · obtain ⟨u,hu,ge⟩ := lower k ha large even xs path
    simpa [minimum,show k≠0 by omega,show k≠2 by omega,show k≠4 by omega]
      using Nat.le_trans ge (cap u hu)
  have cases : k=2 ∨ k=4 := by omega
  rcases cases with rfl|rfl
  · obtain ⟨u,hu,ge⟩ := obstruction 2 126250 (by decide) ha (by decide)
      (fun x g lt => (excludedInclusive table2 (by decide) 0 (by decide) (by decide) (blockFits ha) x g lt).weaken) xs path
    exact Nat.le_trans ge (cap u hu)
  · obtain ⟨u,hu,ge⟩ := obstruction 4 1203220310 (by decide) ha (by decide)
      (fun x g lt => (excludedInclusive table4 (by decide) 0 (by decide) (by decide) (blockFits ha) x g lt).weaken) xs path
    exact Nat.le_trans ge (cap u hu)

theorem Path.ofWalk {M x z : Nat} {xs : List Nat} (w : Walk x xs z)
    (cap : ∀ u ∈ x::xs, u ≤ M) : Path M x z := by
  induction xs generalizing x with
  | nil => rw [show x=z from w] at cap ⊢; exact .stop (cap _ (by simp))
  | cons y ys ih =>
    obtain ⟨s,t⟩ := w
    exact .cons (cap _ (by simp)) s (ih t (fun u hu => cap u (List.mem_cons_of_mem _ hu)))

/-- All natural exponents, including 0, the two small exceptions and odd k. -/
theorem classification (k M : Nat) :
    (∃ xs : List Nat, Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k%2=0 ∧ minimum k ≤ M := by
  by_cases even : k%2=0
  · rw [and_iff_right even]
    by_cases large : 6 ≤ k
    · simpa [minimum,show k≠0 by omega,show k≠2 by omega,show k≠4 by omega,peak]
        using exact_peak k large even M
    have cases : k=0 ∨ k=2 ∨ k=4 := by omega
    rcases cases with rfl|rfl|rfl
    · constructor
      · rintro ⟨xs,w,l⟩
        have last {x z : Nat} {ys : List Nat} (h : Walk x ys z) : z ∈ x::ys := by
          induction ys generalizing x with
          | nil => exact List.mem_cons.mpr (.inl (show x=z from h).symm)
          | cons a ys ih => exact List.mem_cons_of_mem _ (ih (x:=a) (by exact (show Step x a ∧ Walk a ys z from h).2))
        exact l _ (last w)
      · intro le
        exact ((show Path 2 1 2 from .cons (by decide) (.inl rfl) (.stop (by decide))).mono le).walk
    · constructor
      · rintro ⟨xs,w,l⟩
        exact (blockLower 2 1 M (by decide) (by decide) (by simpa using Path.ofWalk w l)).2
      · intro le; exact ((small2 0).plain.mono le).walk
    · constructor
      · rintro ⟨xs,w,l⟩
        exact (blockLower 4 1 M (by decide) (by decide) (by simpa using Path.ofWalk w l)).2
      · intro le; exact ((small4 0).plain.mono le).walk
  · constructor
    · rintro ⟨xs,w,_⟩
      exact False.elim (oddImpossible k (by omega) xs w)
    · exact fun h => False.elim (even h.1)

end Peak
