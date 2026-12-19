module

public import Peak.Cuts

@[expose] public section

namespace Peak
open Barrier

-- Extend both sides to a common width. This also handles a short block
-- followed by any number of zeroes in the reversed predecessor.
private theorem mirrorAt {k m d : Nat} (hk : 1 ≤ k) (hm : Good (10^k) m)
    (fit : m*(10^k+1) < 10^(k+d)) :
    rev (k+d) (m*(10^k+1)) = rev d m * (10^k+1) := by
  have sm : m < 10^d := by
    rw [Nat.pow_add,Nat.mul_comm (10^k)] at fit
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left m (Nat.le_succ _)) fit)
  have short : m < 10^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]; exact hm.1
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<10) (n:=k+1))
  rw [←pad _ _ _ fit, Nat.mul_right_comm _ (10^k+1), ←pad _ _ _ sm,
    show k+d+(k+1)=k+(k+1)+d by omega, pad _ _ _ (goodFit k m hk hm),
    (mirror k m hm).1, show d+(k+1)=k+1+d by omega, pad _ _ _ short, Nat.mul_right_comm]

private theorem unflip {k x w m : Nat} (hk : 1 ≤ k) (lo : 10^w ≤ x)
    (hi : x < 10^(w+1)) (e : rev (w+1) x = m*(10^k+1))
    (h : Safe (10^k) (rev (w+1) x) ∨ Padded (10^k) (rev (w+1) x)) :
    ∃ q, x = q*(10^k+1) ∧ Step q m := by
  have last : 0 < rev (w+1) x % 10 := by
    rw [lastDigit _ _ hi]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa)
  have nz : 0 < m%10 := by
    have ten : 10^k%10=0 := by cases k with
      | zero => omega
      | succ k => simp [Nat.pow_succ]
    rw [e,Nat.mul_mod,show (10^k+1)%10=1 by omega,Nat.mul_one,Nat.mod_mod] at last
    exact last
  have good : Good (10^k) m := by
    rcases h with ⟨a,ha,ga⟩|⟨a,ha,hz,_⟩
    · rwa [Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (e.symm.trans ha)]
    · have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (e.symm.trans ha)
      omega
  have fit := bound (w+1) x
  rw [e] at fit
  have le : k ≤ w := by
    apply Nat.le_of_not_gt; intro lt
    have := Nat.pow_le_pow_right (by decide : 0<10) (show w+1≤k by omega)
    have h1 := Nat.mul_le_mul_right (10^k+1) (show 1 ≤ m by omega)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_assoc] at fit
  have sm : m < 10^(d+1) := by
    rw [Nat.pow_add 10 k,Nat.mul_comm (10^k)] at fit
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left m (Nat.le_succ _)) fit)
  have eq := mirrorAt hk good fit
  rw [←Nat.add_assoc,←e,invol _ _ hi] at eq
  refine ⟨rev (d+1) m,eq,.inr ⟨d,?_,bound _ _,(invol _ _ sm).symm⟩⟩
  rw [rev]
  have := Nat.mul_le_mul_right (10^d) nz
  omega

/-- A path in the smaller graph. Keep only edges that are still legal
    after multiplication by P. Vertices are bounded by C, not C*P. -/
inductive Trace (P C : Nat) : Nat → Nat → Prop
  | stop {x} : x ≤ C → Trace P C x x
  | cons {x y z} : x ≤ C → Step x y → Step (x*P) (y*P) → Trace P C y z → Trace P C x z

theorem Trace.plain {P C x y} (h : Trace P C x y) : Path C x y := by
  induction h with
  | stop hx => exact .stop hx
  | cons hx e _ _ ih => exact .cons hx e ih

theorem Trace.scaled {P C x y} (h : Trace P C x y) : Path (C*P) (x*P) (y*P) := by
  induction h with
  | stop hx => exact .stop (Nat.mul_le_mul_right _ hx)
  | cons hx _ e _ ih => exact .cons (Nat.mul_le_mul_right _ hx) e ih

-- Below the large-peak barrier, a suffix with no further gate projects
-- to an ordinary path after dividing every vertex by 10^k + 1.
private theorem project {k m C M : Nat} (hk : 1 ≤ k) (hm : m < 10^k)
    (low : M < 20*(10^k*10^k)) (le : M < (C+1)*(10^k+1))
    {x : Nat} {xs : List Nat} (w : Walk x xs (m*(10^k+1)))
    (cap : ∀ u ∈ x::xs, u ≤ M) (ng : ¬ HasGate (10^k) x xs)
    (nf : ¬ Fives (10^k) x) : ∃ q, x=q*(10^k+1) ∧ Trace (10^k+1) C q m := by
  have fit {a : Nat} (h : a*(10^k+1) ≤ M) : a ≤ C :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h le))
  induction xs generalizing x with
  | nil =>
    have e : x=m*(10^k+1) := w
    exact ⟨m,e,.stop (fit (e ▸ cap x (by simp)))⟩
  | cons y ys ih =>
    obtain ⟨step,tail⟩ := w
    have cap' : ∀ u ∈ y::ys, u ≤ M := fun u hu => cap u (List.mem_cons_of_mem _ hu)
    have ng' : ¬ HasGate (10^k) y ys := fun h => ng (.inr h)
    have nf' : ¬ Fives (10^k) y := by
      intro f
      rcases step with rfl|⟨d,l,h,rfl⟩
      · unfold Fives at f; omega
      · exact nf (flipFives _ _ _ (Nat.lt_of_le_of_lt (cap x (by simp)) low) l h f)
    obtain ⟨q,e,p⟩ := ih tail cap' ng' nf'
    have h : ∃ a, x = a*(10^k+1) ∧ Step a q := by
      rcases step with rfl|⟨d,l,h,rfl⟩
      · have ten : 10^k%10=0 := by cases k with
          | zero => omega
          | succ t => simp [Nat.pow_succ]
        have eq := congrArg (· % 2) e
        simp [Nat.mul_mod, show (10^k+1)%2=1 by omega] at eq
        have even : q = 2*(q/2) := by omega
        refine ⟨q/2,?_,.inl even⟩
        rw [even,Nat.mul_assoc] at e
        omega
      · have hz : Safe (10^k) (m*(10^k+1)) :=
          ⟨m,rfl,by unfold Good; rw [Nat.div_eq_of_lt hm]; omega⟩
        have c := backward k hk ys _ _ tail hz
          (fun u hu => Nat.lt_of_le_of_lt (cap' u hu) low) ng'
        apply unflip hk l h e
        exact c.imp_right (fun v => v.resolve_right nf')
    obtain ⟨a,rfl,s⟩ := h
    exact ⟨a,rfl,.cons (fit (cap _ (by simp))) s (e ▸ step) p⟩

theorem lastGateTrace (k m C M : Nat) (hk : 1 ≤ k) (hm : m < 10^k)
    (low : M < 20*(10^k*10^k)) (le : M < (C+1)*(10^k+1))
    (h : Path M 1 (m*(10^k+1))) :
    ∃ q, Gate (10^k) (q*(10^k+1)) ∧ 2*q ≤ C ∧
      ¬ Reject (M+1) (m*(10^k+1)) (q*(10^k+1)) ∧ Trace (10^k+1) C (2*q) m := by
  obtain ⟨xs,w,cap⟩ := h.walk
  rcases gate_or_peak k m hk hm xs w with g|⟨u,hu,ge⟩
  · clear h
    suffices ∀ start, Walk start xs (m*(10^k+1)) → (∀ u ∈ start::xs, u ≤ M) →
        HasGate (10^k) start xs → (∀ S, Back (M+1) S → ¬ S 1 → ¬ S start) →
        ∃ q, Gate (10^k) (q*(10^k+1)) ∧ 2*q ≤ C ∧
      ¬ Reject (M+1) (m*(10^k+1)) (q*(10^k+1)) ∧ Trace (10^k+1) C (2*q) m from
      this 1 w cap g (fun _ _ h => h)
    clear w cap g
    intro start w cap g clearPrefix
    induction xs generalizing start with
    | nil => exact False.elim g
    | cons y ys ih =>
      obtain ⟨edge,tail⟩ := w
      have l : ∀ u ∈ y::ys, u ≤ M := fun u hu => cap u (List.mem_cons_of_mem _ hu)
      by_cases later : HasGate (10^k) y ys
      · exact ih y tail l later (fun S b h1 hy =>
          clearPrefix S b h1 (b start y (Nat.lt_succ_of_le (cap start (by simp))) edge hy))
      rw [HasGate] at g
      obtain ⟨gate,rfl⟩ := g.resolve_right later
      have nf : ¬ Fives (10^k) (2*start) := by unfold Fives; omega
      obtain ⟨a,e,p⟩ := project hk hm low le tail l later nf
      obtain ⟨q,hq⟩ := gate.2.2
      rw [Nat.mul_comm] at hq
      subst start
      rw [←Nat.mul_assoc] at e
      have eq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) e
      subst a
      have b := l (2*(q*(10^k+1))) (by simp)
      rw [←Nat.mul_assoc] at b
      refine ⟨q,gate,Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt b le)),?_,p⟩
      rintro ⟨S,⟨hx,h1,back⟩|⟨hy,hz,fwd⟩⟩
      · exact clearPrefix S back h1 hx
      · exact hz (propagate fwd tail (fun u hu => Nat.lt_succ_of_le (l u hu)) hy)
  · have := cap u hu; omega

theorem lastGateBelow (k m C M : Nat) (hk : 1 ≤ k) (hm : m < 10^k)
    (low : M < 20*(10^k*10^k)) (le : M < (C+1)*(10^k+1))
    (h : Path M 1 (m*(10^k+1))) :
    ∃ q, Gate (10^k) (q*(10^k+1)) ∧ 2*q ≤ C ∧ Path C (2*q) m := by
  obtain ⟨q,g,b,_,t⟩ := lastGateTrace k m C M hk hm low le h
  exact ⟨q,g,b,t.plain⟩

end Peak
