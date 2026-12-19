module

public import Peak.Transfer
public import Peak.PlainCuts
public import Peak.SmallCuts
public import Peak.SmallSeeds

@[expose] public section

namespace Peak
open Barrier

-- These are the only two kinds of multipliers needed immediately before a
-- reversal. In the second case the extra digit is a trailing zero.
private def Usable (B x : Nat) := Good B x ∨ (10*B ≤ x ∧ x%10=0)

private theorem smallGood {B x : Nat} (h : x < B) : Good B x := by
  unfold Good
  rw [Nat.div_eq_of_lt h]
  omega

private theorem flipBack {k x w : Nat} (hk : 2 ≤ k) (hx : x ≤ limit k)
    (lo : 10^w ≤ x) (hi : x < 10^(w+1)) (h : Usable (10^k) (rev (w+1) x)) :
    Usable (10^k) x ∧ Step (x*(10^k+1)) (rev (w+1) x*(10^k+1)) := by
  have g : Good (10^k) (rev (w+1) x) := by
    refine h.resolve_right ?_
    rintro ⟨_,zero⟩
    rw [lastDigit w _ hi] at zero
    have := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10) (n:=w))).mpr
      (show 1*10^w ≤ x by omega)
    omega
  by_cases narrow : w ≤ k
  · have gx : Good (10^k) x := by
      by_cases eq : w=k
      · subst w
        simpa [invol _ _ hi] using (mirror _ _ g).2
      · exact smallGood (Nat.lt_of_lt_of_le hi
          (Nat.pow_le_pow_right (by decide) (show w+1≤k by omega)))
    exact ⟨.inl gx,liftRev (by omega) gx lo hi⟩
  have cap := (limitBounds hk).2
  have eq : w = k+1 := by
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.pow_le_pow_right (by decide : 0<10) (show k+2 ≤ w by omega)
    rw [Nat.pow_add] at this
    omega
  subst w
  let y := rev (k+1+1) x
  have fit : y < 10^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]; exact g.1
  have e : x = rev (k+1) y * 10 := (invol _ _ hi).symm.trans (pad (k+1) 1 y fit)
  have xp : x*(10^k+1) = rev (k+(k+1)) (y*(10^k+1)) * 10 := by
    rw [(mirror k y g).1, Nat.mul_right_comm, ←e]
  refine ⟨.inr ⟨by rw [Nat.pow_succ,Nat.mul_comm] at lo; exact lo,by rw [e]; simp⟩,
    .inr ⟨k+(k+1),?_,?_,?_⟩⟩
  · rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul lo (by omega)
  · rw [xp,Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (bound _ _) (by decide)
  · change y*(10^k+1) = _
    rw [xp,rev,Nat.mul_mod_left,Nat.zero_mul,Nat.zero_add,Nat.mul_div_cancel _ (by decide)]
    exact (invol _ _ (goodFit k y (by omega) g)).symm

private theorem goodHalf {B x : Nat} (pos : 0 < B) (h : Good B (2*x)) : Good B x := by
  have hq : 2*(x/B) ≤ 2*x/B := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self x B)
  unfold Good at *
  omega

-- A number of k+1 digits beginning and ending with 5 cannot be reached
-- under this cap. Doubling cannot produce it, and reversal stays in the class.
private theorem noFive {k x : Nat} (hk : 2 ≤ k) (even : k%2=0)
    (h : Path (limit k) 1 x) (lo : 5*10^k ≤ x) (hi : x < 6*10^k) (five : x%10=5) : False := by
  have cap := (limitBounds hk).2
  have e : 10^(k/2)*10^(k/2) = 10^k := by rw [←Nat.pow_add,show k/2+k/2=k by omega]
  have back : Back (limit k+1) (Fives (10^(k/2))) := by
    rintro u v l (rfl|⟨w,a,b,rfl⟩) f
    · unfold Fives at f; omega
    · apply flipFives _ _ _ _ a b f
      rw [e]; omega
  have f : Fives (10^(k/2)) x := by unfold Fives; rw [e]; exact ⟨lo,hi,five⟩
  suffices Fives (10^(k/2)) 1 by unfold Fives at this; omega
  clear lo hi five
  suffices ∀ u v, Path (limit k) u v → Fives (10^(k/2)) v → Fives (10^(k/2)) u from
    this 1 x h f
  intro u v p
  induction p with
  | stop => exact id
  | cons l s _ ih => exact fun g => back _ _ (Nat.lt_succ_of_le l) s (ih g)

private theorem clear {M x m : Nat} (pre : Path M 1 x) (post : Path M (2*x) m) :
    ¬ Reject (M+1) m x := by
  rintro ⟨S,⟨hx,h1,b⟩|⟨hy,hz,f⟩⟩
  · apply h1
    suffices ∀ u v, Path M u v → S v → S u from this _ _ pre hx
    intro u v p
    induction p with
    | stop => exact id
    | cons l s _ ih => exact fun g => b _ _ (Nat.lt_succ_of_le l) s (ih g)
  · obtain ⟨xs,w,l⟩ := post.walk
    exact hz (propagate f w (fun u hu => Nat.lt_succ_of_le (l u hu)) hy)

private theorem next {k m x y : Nat} (hk : 2 ≤ k) (even : k%2=0) (hm : m < 10^k)
    (pre : Path (limit k) 1 x) (s : Step x y) (post : Path (limit k) y m)
    (lift : Usable (10^k) x → Path (limit k*(10^k+1)) 1 (x*(10^k+1))) (hy : Usable (10^k) y) :
    Path (limit k*(10^k+1)) 1 (y*(10^k+1)) := by
  have lx := pre.last
  have ly : y ≤ limit k := by cases post with | stop l => exact l | cons l => exact l
  have follow (u : Usable (10^k) x) (e : Step (x*(10^k+1)) (y*(10^k+1))) :
      Path (limit k*(10^k+1)) 1 (y*(10^k+1)) :=
    (lift u).trans (.cons (Nat.mul_le_mul_right _ lx) e (.stop (Nat.mul_le_mul_right _ ly)))
  rcases s with rfl|⟨w,lo,hi,rfl⟩
  · by_cases eq : 2*x = limit k
    · rw [eq]; exact atPeak k hk even
    apply follow _ (.inl (Nat.mul_assoc ..))
    left
    rcases hy with g|⟨big,z⟩
    · exact goodHalf (Nat.pow_pos (by decide)) g
    have cap := (limitBounds hk).2
    by_cases zero : x%10=0
    · have hq := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10) (n:=k))).mpr
        (show x < 10*10^k by omega)
      unfold Good; omega
    by_cases lo : 6*10^k ≤ x
    · apply False.elim
      apply clear pre post
      by_cases large : 6 ≤ k
      · rw [limitLarge large] at ly eq ⊢
        exact plainCuts k m x large hm lo (by omega) (Nat.lt_of_le_of_ne ly eq)
      · exact smallCuts k m x _ (limitSmall hk even (by omega)) hm lo (by omega) (by omega)
    exact False.elim (noFive hk even pre (by omega) (by omega) (by omega))
  · exact (flipBack hk lx lo hi hy).elim follow

/-- A path to a block under the smaller cap suffices, even if some of its
    reversals involve carries. At the critical doubling we restart at the
    known peak instead of scaling its incoming path. -/
theorem liftFactor (k m : Nat) (hk : 2 ≤ k) (even : k%2=0) (hm : m < 10^k)
    (h : Path (limit k) 1 m) : Path (limit k*(10^k+1)) 1 (m*(10^k+1)) := by
  suffices ∀ x, Path (limit k) x m → Path (limit k) 1 x →
      (Usable (10^k) x → Path (limit k*(10^k+1)) 1 (x*(10^k+1))) → Path (limit k*(10^k+1)) 1 (m*(10^k+1)) from
    this 1 h (.stop (limitBounds hk).1) (fun _ => by simpa using attain k hk even)
  clear h
  intro x p
  induction p with
  | stop => exact fun _ lift => lift (.inl (smallGood hm))
  | @cons x y z lx s post ih =>
    intro pre lift
    have ly : y ≤ limit k := by cases post with | stop l => exact l | cons l => exact l
    exact ih hm (pre.trans (.cons lx s (.stop ly))) (next hk even hm pre s post lift)

/-- Exact transfer for arbitrary blocks, with no change to the move rules. -/
theorem blockCriterion (k m : Nat) (hk : 1 ≤ k) (hm : m < 10^k) :
    Path (minimum k) 1 (m*(10^k+1)) ↔ k%2=0 ∧ Path (limit k) 1 m := by
  rw [normalized hk]
  constructor
  · intro p
    have e := (blockLower k m _ hk hm p).1
    have lo : 2 ≤ k := by omega
    obtain ⟨_,t⟩ := (criterion k m lo hm).mp p
    refine ⟨e,?_⟩
    by_cases large : 6 ≤ k
    · rw [limitLarge large] at t ⊢
      exact (reachFactor k large e).trans t.plain
    exact smallSeeds k _ m (limitSmall lo e (by omega)) hm t.plain
  · exact fun ⟨e,p⟩ => liftFactor k m (by omega) e hm p

/-- At every width the threshold agrees with the single block exactly when
    the smaller search succeeds. The conclusion quantifies over all caps. -/
theorem thresholds (k m : Nat) (hk : 1 ≤ k) (hm : m < 10^k) :
    (∀ M, Path M 1 (m*(10^k+1)) ↔ minimum k ≤ M) ↔ k%2=0 ∧ Path (limit k) 1 m := by
  rw [←blockCriterion k m hk hm]
  exact ⟨fun h => (h _).mpr (Nat.le_refl _),
    fun h M => ⟨fun p => (blockLower k m M hk hm p).2,h.mono⟩⟩

end Peak
