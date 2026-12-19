module

public import Peak.Pairs
public import Peak.Exact

@[expose] public section

namespace Peak
namespace Pair

-- The strict cut is at 13 B², which is above the peak for a single copy pair.
def cap : Q := ⟨13000000000000,26000000000000,13000000000000⟩
def target (a b : Nat) : Q :=
  ⟨(a*100000+b)*1000001, a*100000*1000001+(a*100000+b)*1000000, a*100000*1000000⟩

def closed (a b : Nat) (C : Cut) :=
  find C (target a b) && C.all (fun p => (num 1).lt p.val && backwardTest C cap p)

def predecessors37 : Cut :=
  [⟨3,1,1,73,6,1,7,5⟩,
   ⟨7,1,1,37,6,1,3,5⟩,
   ⟨7,1,1,37,6,1,30,6⟩,
   ⟨3,1,1,73,6,1,70,6⟩,
   ⟨35,2,1,185,6,1,15,5⟩,
   ⟨15,2,1,365,6,1,35,5⟩,
   ⟨51,2,1,581,6,1,53,5⟩,
   ⟨53,2,1,563,6,1,51,5⟩]

theorem closed37 : closed 3 7 predecessors37 := by decide +kernel

def predecessors59 : Cut :=
  [⟨5,1,1,95,6,1,9,5⟩,
   ⟨9,1,1,59,6,1,5,5⟩,
   ⟨9,1,1,59,6,1,50,6⟩,
   ⟨5,1,1,95,6,1,90,6⟩,
   ⟨45,2,1,295,6,1,25,5⟩,
   ⟨25,2,1,475,6,1,45,5⟩,
   ⟨52,2,1,592,6,1,54,5⟩,
   ⟨54,2,1,574,6,1,52,5⟩,
   ⟨26,2,1,296,6,1,27,5⟩,
   ⟨27,2,1,287,6,1,26,5⟩,
   ⟨72,2,1,692,6,1,62,5⟩,
   ⟨135,3,1,1435,6,1,13,4⟩,
   ⟨62,2,1,782,6,1,72,5⟩,
   ⟨36,2,1,346,6,1,31,5⟩,
   ⟨31,2,1,5341,6,1,531,5⟩,
   ⟨31,2,1,391,6,1,36,5⟩,
   ⟨13,2,1,643,6,1,63,5⟩,
   ⟨155,3,1,1955,6,1,18,4⟩,
   ⟨63,2,1,193,6,1,13,5⟩,
   ⟨775,3,1,9775,6,1,9,3⟩,
   ⟨81,2,1,5591,6,1,551,5⟩,
   ⟨9,1,1,5779,6,1,577,5⟩,
   ⟨9,1,1,5779,6,1,5770,6⟩,
   ⟨775,3,1,9775,6,1,90,4⟩,
   ⟨45,2,1,28895,6,1,2885,5⟩,
   ⟨3875,4,1,48875,6,1,45,3⟩,
   ⟨5882,4,1,59882,6,1,54,3⟩,
   ⟨54,2,1,57884,6,1,5783,5⟩,
   ⟨2941,4,1,29941,6,1,27,3⟩,
   ⟨72,2,1,14992,6,1,1492,5⟩,
   ⟨36,2,1,7496,6,1,746,5⟩,
   ⟨18,2,1,3748,6,1,373,5⟩,
   ⟨647,3,1,6947,6,1,63,4⟩,
   ⟨373,3,1,8473,6,1,81,4⟩]

theorem closed59 : closed 5 9 predecessors59 := by decide +kernel

def predecessors67 : Cut :=
  [⟨6,1,1,76,6,1,7,5⟩,
   ⟨7,1,1,67,6,1,6,5⟩,
   ⟨7,1,1,67,6,1,60,6⟩,
   ⟨35,2,1,335,6,1,3,4⟩,
   ⟨6,1,1,76,6,1,70,6⟩,
   ⟨35,2,1,335,6,1,30,5⟩,
   ⟨3,1,1,533,6,1,53,5⟩,
   ⟨3,1,1,533,6,1,530,6⟩,
   ⟨3,1,1,38,6,1,35,6⟩,
   ⟨175,3,1,1675,6,1,15,4⟩,
   ⟨15,2,1,2665,6,1,265,5⟩,
   ⟨53,2,1,83,6,1,3,5⟩,
   ⟨51,2,1,5761,6,1,571,5⟩,
   ⟨562,3,1,5662,6,1,51,4⟩]

theorem closed67 : closed 6 7 predecessors67 := by decide +kernel

def predecessors79 : Cut :=
  [⟨7,1,1,97,6,1,9,5⟩,
   ⟨9,1,1,79,6,1,7,5⟩,
   ⟨9,1,1,79,6,1,70,6⟩,
   ⟨7,1,1,97,6,1,90,6⟩,
   ⟨45,2,1,395,6,1,35,5⟩,
   ⟨35,2,1,485,6,1,45,5⟩,
   ⟨53,2,1,593,6,1,54,5⟩,
   ⟨54,2,1,584,6,1,53,5⟩,
   ⟨265,3,1,2965,6,1,27,4⟩,
   ⟨72,2,1,5692,6,1,562,5⟩,
   ⟨36,2,1,2846,6,1,281,5⟩,
   ⟨182,3,1,6482,6,1,63,4⟩]

theorem closed79 : closed 7 9 predecessors79 := by decide +kernel

private theorem before {M x y : Nat} {S : Nat → Prop} (back : Back M S)
    {N : Nat} (hle : N < M) (p : Path N x y) (hy : S y) : S x := by
  induction p with
  | stop => exact hy
  | cons h e _ ih => exact back _ _ (Nat.lt_of_le_of_lt h hle) e (ih hy)

theorem block (a b t N : Nat) (hN : N < 13*(10^(6+t)*10^(6+t)))
    (bad : special a b) :
    ¬ Path N 1 ((a*10^(5+t)+b)*(10^(6+t)+1)) := by
  have hc : ∃ C, closed a b C = true := by
    rcases bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,closed37⟩
    · exact ⟨_,closed59⟩
    · exact ⟨_,closed67⟩
    · exact ⟨_,closed79⟩
  obtain ⟨C,c⟩ := hc
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at c
  have h : N < cap.atN t := by
    rw [show cap.atN t = 13*(10^(6+t)*10^(6+t)) by
      simp only [cap,Q.atN,Nat.pow_add,zp t]; grind]
    exact hN
  have ht : (target a b).atN t = (a*10^(5+t)+b)*(10^(6+t)+1) := by
    simp only [target,Q.atN,Nat.pow_add,zp t]; grind
  rw [←ht]
  intro path
  have back := backValid (C:=C) (M:=cap) (fun p hp => (c.2 p hp).2) t
  obtain ⟨p,hp,e⟩ := before back h path (member c.1 t)
  have := Q.less (c.2 p hp).1 t
  rw [num_at,e] at this
  omega

end Pair

theorem pairBlocked (k j a b : Nat) (hk : 6 ≤ k) (eq : j+1=k) (bad : Pair.special a b) :
    ¬ Path (peak k) 1 ((a*10^j+b)*(10^k+1)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  have size : 1000000 ≤ 10^(6+t) := Nat.pow_le_pow_right (by decide : 0<10) hk
  rw [show j=5+t by omega]
  apply Pair.block a b t _ _ bad
  have := Nat.mul_le_mul_right (10^(6+t)) size
  unfold peak
  grind

theorem pairBlockedRev (k j a b : Nat) (hk : 6 ≤ k) (eq : j+1=k) (bad : Pair.special a b) :
    ¬ Path (peak k) 1 ((b*10^j+a)*(10^k+1)) := by
  have digits : 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 := by unfold Pair.special at bad; omega
  obtain ⟨ha,la,hb,lb⟩ := digits
  intro path
  exact pairBlocked k j a b hk eq bad (path.trans
    (Pair.flip _ _ _ _ _ (by omega) (by omega) hb lb ha la (Nat.mul_le_mul_right _ (by omega))))

end Peak
