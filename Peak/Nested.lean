module

public import Peak.Exact
public import Peak.Projection

@[expose] public section
open Barrier
namespace Peak

-- At this smaller scale even five times the square is out of reach, so
-- the quotient path stays inside the multiples of the inner block.
theorem innerDvd (j C x : Nat) (hj : 1 ≤ j) (small : C < 5*(10^j*10^j))
    (h : Path C x (10^j+1)) : 10^j+1 ∣ x := by
  obtain ⟨xs,w,l⟩ := h.walk
  have b : 10 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
  have safe : Safe (10^j) (10^j+1) :=
    ⟨1,by simp,by unfold Good; rw [Nat.div_eq_of_lt (by omega : 1 < 10^j)]; omega⟩
  have noGate : ¬ HasGate (10^j) x xs := by
    intro g
    obtain ⟨u,hu,ge⟩ := gate_height _ _ _ g
    have := l u hu
    omega
  have hx := backward j hj xs x _ w safe (fun u hu => by have := l u hu; omega) noGate
  rcases hx with ⟨m,he,_⟩|⟨m,he,_⟩|⟨hl,_⟩
  · exact ⟨m,by rw [he,Nat.mul_comm]⟩
  · exact ⟨m,by rw [he,Nat.mul_comm]⟩
  · have := l x (by simp); omega

private theorem innerGate (A q : Nat) (size : 10000 ≤ A) (ten : A%10=0)
    (gate : Gate (A*100) (q*(A*100+1))) (dvd : A+1 ∣ 2*q) :
    1210*(A+1) ≤ 2*q := by
  have cop : Nat.Coprime (A+1) 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec,show (A+1)%2=1 by omega]
    decide
  obtain ⟨t,he⟩ := cop.dvd_of_dvd_mul_left dvd
  obtain ⟨ge,last,_⟩ := gate
  have residue : t%10=5 := by
    rw [he,Nat.mul_mod, Nat.mul_mod (A+1),show (A+1)%10=1 by omega,
      show (A*100+1)%10=1 by omega] at last
    omega
  have lo : 600 ≤ t := by
    apply Nat.le_of_not_gt
    intro lt
    have ubi := Nat.mul_le_mul_left (A+1) (show t ≤ 599 by omega)
    rw [←he] at ubi
    have ub := Nat.mul_le_mul_right (A*100+1) ubi
    have := Nat.mul_le_mul_left A size
    grind
  have := Nat.mul_le_mul_left (A+1) (show 605 ≤ t by omega)
  rw [←he] at this
  omega

/-- A second pair of repeated blocks forces a strictly higher peak.
    The gap between widths is two, so B = 100*A. -/
theorem nestedLower (j M : Nat) (hj : 4 ≤ j)
    (path : Path M 1 ((10^j+1)*(10^(j+2)+1))) :
    1210*(10^j+1)*(10^(j+2)+1) ≤ M := by
  have sz : 10000 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
  have ten : 10^j % 10=0 := by
    cases j with
    | zero => omega
    | succ j => simp [Nat.pow_succ]
  have eq : 10^(j+2) = 10^j*100 := by rw [Nat.pow_add]
  let C := 1210*(10^j+1)-1
  have small : C < 5*(10^j*10^j) := by
    have := Nat.mul_le_mul_left (10^j) sz
    unfold C; omega
  apply Nat.le_of_not_gt
  intro lt
  have low : M < 20*(10^(j+2)*10^(j+2)) := by
    have := Nat.mul_le_mul_left (10^j) sz
    rw [eq] at lt ⊢
    grind
  have le : M < (C+1)*(10^(j+2)+1) := by
    rwa [show C+1 = 1210*(10^j+1) by unfold C; omega]
  obtain ⟨q,g,hq,w⟩ := lastGateBelow (j+2) (10^j+1) C M (by omega) (by omega) low le path
  rw [eq] at g
  have := innerGate _ q sz ten g (innerDvd j C _ (by omega) small w)
  unfold C at hq; omega

/-- The excluded targets meet the elementary coprimality criterion. -/
theorem nestedCoprime (j : Nat) (even : j%2=0) :
    Nat.Coprime ((10^j+1)*(10^(j+2)+1)) 33 := by
  have e : ∀ i : Nat, 10^(2*i)%33=1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec,Nat.mul_mod,Nat.add_mod (10^j),Nat.add_mod (10^(j+2)),
      show j+2=2*(j/2+1) by omega,e,show j=2*(j/2) by omega,e]
  decide

/-- The original peak for a single repeated block fails at every width j+2
    with this choice of multiplier, even though it fits in j+2 digits. -/
theorem nestedImpossible (j : Nat) (hj : 4 ≤ j) :
    ¬ Path ((12*10^(j+2)+410)*(10^(j+2)+1)) 1 ((10^j+1)*(10^(j+2)+1)) := by
  intro p
  have h := nestedLower j _ hj p
  apply Nat.not_le_of_lt _ h
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.pow_add]
  omega

/-- A reachable, admissible multiplier below the block width need not
    preserve the peak.  No assertion about unbounded reachability of the
    product is needed for this counterexample. -/
theorem nestedCounterexample (k : Nat) (hk : 6 ≤ k) (even : k%2=0) :
    ∃ m, 0 < m ∧ m < 10^k ∧ Nat.Coprime (m*(10^k+1)) 33 ∧
      (∃ xs : List Nat, Walk 1 xs m) ∧
      ¬ Path ((12*10^k+410)*(10^k+1)) 1 (m*(10^k+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [Nat.add_comm 2 j] at hk even ⊢
  have hj : 4 ≤ j := by omega
  have ej : j%2=0 := by omega
  refine ⟨10^j+1, Nat.succ_pos _, ?_, nestedCoprime j ej, ?_, nestedImpossible j hj⟩
  · have := Nat.pow_pos (by decide : 0<10) (n:=j)
    rw [Nat.pow_add]; omega
  · obtain ⟨xs,w,_⟩ := (classification j (minimum j)).mpr ⟨ej, Nat.le_refl _⟩
    exact ⟨xs,w⟩

end Peak
