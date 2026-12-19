module

public import Peak.Cuts

@[expose] public section

namespace Peak
namespace Small

-- All vertices in these certificates have three to six decimal digits.
def points (xs : List Nat) : Cut := xs.map fun x =>
  let w := if x < 1000 then 3 else if x < 10000 then 4 else if x < 100000 then 5 else 6
  ⟨x,w,0,0,0,0,0,0⟩

def cuts2 : Nat → Bool × Cut
  | 0 => (false, points [121,242,484,869,968,1210])
  | 1 => (false, points [123,246,294,321,489,492,588,642,879,885,978,984,1176,1230])
  | _ => (false,[])

def cuts4 : Nat → Bool × Cut
  | 0 => (false, points [10021,12001,20042,24002,40084,48004,80069,80168,86108,96008,120010])
  | 1 => (false, points [12003,21084,24006,30021,42069,42168,48012,60042,63348,83148,84138,84336,86124,96024,120030,120084])
  | 2 => (true, points [13051,15031,26003,30062,52006,60025])
  | 3 => (true, points [15281,18251,26503,30562,53006,60035])
  | 4 => (false, points [12009,24018,27069,48036,54138,63084,81042,83145,90021,96072,108276,120090])
  | 5 => (false, points [11021,12011,22042,24022,44084,48044,86188,88069,88168,96088,120110])
  | 6 => (true, points [14051,15041,28003,30082,56006,60065])
  | 7 => (true, points [15291,19251,28503,30582,57006,60075])
  | 8 => (false, points [12017,24034,43042,48068,63169,71021,86084,96136,120170])
  | 9 => (false, points [12019,24038,25169,48076,50338,67084,83042,83305,91021,96152,100676,120190])
  | 10 => (false, points [12021,24042,48084,86169,96168,120210])
  | 11 => (false, points [12023,24046,29084,32021,48092,48169,58168,64042,83369,86185,96184,96338,116336,120230])
  | 12 => (true, points [13571,17531,26053,35062,52106,60125])
  | 13 => (true, points [17781,18771,26553,35562,53106,60135])
  | 14 => (false, points [12029,23269,24058,46538,48116,61184,67039,83564,85042,92021,93076,96232,120290])
  | _ => (false,[])

def checks (B C n : Nat) (data : Nat → Bool × Cut) :=
  (List.range n).all fun i => test (num (C+1)) (num (B-1)) (num (6*B+5+10*i)) (data i)

theorem two : checks 100 1250 2 cuts2 := by decide +kernel
theorem four : checks 10000 120310 15 cuts4 := by decide +kernel

theorem checkedCut {B C n m : Nat} {data : Nat → Bool × Cut}
    (h : checks B C n data) (i : Nat) (hi : i < n) (hm : m < B) :
    Reject (C+1) m (6*B+5+10*i) := by
  have ok := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa only [num_at] using valid ok 0 m (by rw [num_at]; omega)

end Small

/-- All premature doublings for the two exceptional even block lengths. -/
theorem smallCuts (k m x C : Nat) (hc : (k=2 ∧ C=1250) ∨ (k=4 ∧ C=120310))
    (hm : m < 10^k) (lo : 6*10^k ≤ x) (five : x%10=5) (lt : 2*x < C) :
    Reject (C+1) m x := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let i := (x-600)/10
    have hi : i < 2 := by unfold i; omega
    have eq : 6*100+5+10*i=x := by unfold i; omega
    exact eq ▸ Small.checkedCut Small.two i hi hm
  · let i := (x-60000)/10
    have hi : i < 15 := by unfold i; omega
    have eq : 6*10000+5+10*i=x := by unfold i; omega
    exact eq ▸ Small.checkedCut Small.four i hi hm

end Peak
