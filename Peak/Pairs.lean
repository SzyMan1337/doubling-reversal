module

public import Peak.PairRoutes

@[expose] public section

namespace Peak
namespace Pair

-- With j = k-1 these pairs have a small predecessor-closed set.
def special (a b : Nat) : Prop :=
  (a=3 ∧ b=7) ∨ (a=5 ∧ b=9) ∨ (a=6 ∧ b=7) ∨ (a=7 ∧ b=9)

private theorem lift {k : Nat} (r x y : Nat) (h : Tracks (10^r) (10*10^r) x y)
    (hk : 1 ≤ k) (hle : r ≤ k) :
    Path (10*10^k*(10^k+1)) (x*(10^k+1)) (y*(10^k+1)) := by
  have le := Nat.pow_le_pow_right (by decide : 0<10) hle
  have scale : Scale (10^r) (10^k+1) := .inr ⟨k,hk,Nat.pow_pos (by decide),le,rfl⟩
  exact (h _ scale).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 le))

def make (k j a b : Nat) :=
  Path (10*10^k*(10^k+1)) (10^k+1) ((a*10^j+b)*(10^k+1))

private theorem start {k : Nat} (r j a b : Nat)
    (h : Tracks (10^r) (10*10^r) 1 (a*10^j+b))
    (hk : 1 ≤ k) (hle : r ≤ k) : make k j a b := by
  simpa only [Nat.one_mul,make] using lift r 1 (a*10^j+b) h hk hle

-- The base certificate for a given pair determines the starting exponent s+2
-- of the uniform shift. The shift requires d spare places, either one or two.
def claim (a b : Nat) := ∀ k j : Nat, 6 ≤ k → k%2=0 → 1 ≤ j → j < k →
    (a+b=11 → j%2=1) → (special a b → j+1<k) → make k j a b

private theorem climb (a b s d : Nat) (hs : 1 ≤ s) (hd : d=1 ∨ (d=2 ∧ special a b))
    (seed : ∀ k j : Nat, 6 ≤ k → k%2=0 → 1 ≤ j → j < k → j < s+2 →
      (a+b=11 → j%2=1) → (special a b → j+1<k) → make k j a b)
    (grow : ∀ t : Nat, Tracks (10^(s+2+d+t)) (10*10^(s+2+d+t))
      (a*10^(s+t)+b) (a*10^(s+2+t)+b)) : claim a b := by
  intro k j hk even hj lt h11 good
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases large : s+2 ≤ j
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
      have h := ih (s+t) (by omega) (by omega) (by omega)
        (fun h => by have := h11 h; omega) (by omega)
      have cap : s+2+d+t ≤ k := by
        rcases hd with hd|⟨hd,e⟩
        · omega
        · have := good e; omega
      exact Path.trans h (lift _ _ _ (grow t) (by omega) cap)
    · exact seed k j hk even hj lt (by omega) h11 good

private theorem make13 : claim 1 3 := by
  apply climb 1 3 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 1 3 (base13_1 0) (by omega) (by omega)
    · exact start 6 2 1 3 (base13_2 0) (by omega) (by omega)
    · exact start 6 3 1 3 (base13_3 0) (by omega) (by omega)
    · exact start 6 4 1 3 (base13_4 0) (by omega) (by omega)
  · intro t
    have h := grow13 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make14 : claim 1 4 := by
  apply climb 1 4 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 1 4 (base14_1 0) (by omega) (by omega)
    · exact start 6 2 1 4 (base14_2 0) (by omega) (by omega)
    · exact start 6 3 1 4 (base14_3 0) (by omega) (by omega)
    · exact start 6 4 1 4 (base14_4 0) (by omega) (by omega)
    · exact start 6 5 1 4 (base14_5 0) (by omega) (by omega)
    · exact start 8 6 1 4 (base14_6 0) (by omega) (by omega)
  · intro t
    have h := grow14 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make16 : claim 1 6 := by
  apply climb 1 6 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 1 6 (base16_1 0) (by omega) (by omega)
    · exact start 6 2 1 6 (base16_2 0) (by omega) (by omega)
    · exact start 6 3 1 6 (base16_3 0) (by omega) (by omega)
    · exact start 6 4 1 6 (base16_4 0) (by omega) (by omega)
    · exact start 6 5 1 6 (base16_5 0) (by omega) (by omega)
    · exact start 8 6 1 6 (base16_6 0) (by omega) (by omega)
  · intro t
    have h := grow16 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make17 : claim 1 7 := by
  apply climb 1 7 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 1 7 (base17_1 0) (by omega) (by omega)
    · exact start 6 2 1 7 (base17_2 0) (by omega) (by omega)
    · exact start 6 3 1 7 (base17_3 0) (by omega) (by omega)
    · exact start 6 4 1 7 (base17_4 0) (by omega) (by omega)
    · exact start 6 5 1 7 (base17_5 0) (by omega) (by omega)
    · exact start 8 6 1 7 (base17_6 0) (by omega) (by omega)
  · intro t
    have h := grow17 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make19 : claim 1 9 := by
  apply climb 1 9 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 1 9 (base19_1 0) (by omega) (by omega)
    · exact start 6 2 1 9 (base19_2 0) (by omega) (by omega)
    · exact start 6 3 1 9 (base19_3 0) (by omega) (by omega)
    · exact start 6 4 1 9 (base19_4 0) (by omega) (by omega)
    · exact start 6 5 1 9 (base19_5 0) (by omega) (by omega)
    · exact start 8 6 1 9 (base19_6 0) (by omega) (by omega)
  · intro t
    have h := grow19 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make23 : claim 2 3 := by
  apply climb 2 3 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 2 3 (base23_1 0) (by omega) (by omega)
    · exact start 6 2 2 3 (base23_2 0) (by omega) (by omega)
    · exact start 6 3 2 3 (base23_3 0) (by omega) (by omega)
    · exact start 6 4 2 3 (base23_4 0) (by omega) (by omega)
  · intro t
    have h := grow23 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make25 : claim 2 5 := by
  apply climb 2 5 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 2 5 (base25_1 0) (by omega) (by omega)
    · exact start 6 2 2 5 (base25_2 0) (by omega) (by omega)
    · exact start 6 3 2 5 (base25_3 0) (by omega) (by omega)
    · exact start 6 4 2 5 (base25_4 0) (by omega) (by omega)
    · exact start 6 5 2 5 (base25_5 0) (by omega) (by omega)
    · exact start 8 6 2 5 (base25_6 0) (by omega) (by omega)
  · intro t
    have h := grow25 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make26 : claim 2 6 := by
  apply climb 2 6 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 2 6 (base26_1 0) (by omega) (by omega)
    · exact start 6 2 2 6 (base26_2 0) (by omega) (by omega)
    · exact start 6 3 2 6 (base26_3 0) (by omega) (by omega)
    · exact start 6 4 2 6 (base26_4 0) (by omega) (by omega)
  · intro t
    have h := grow26 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make28 : claim 2 8 := by
  apply climb 2 8 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 2 8 (base28_1 0) (by omega) (by omega)
    · exact start 6 2 2 8 (base28_2 0) (by omega) (by omega)
    · exact start 6 3 2 8 (base28_3 0) (by omega) (by omega)
    · exact start 6 4 2 8 (base28_4 0) (by omega) (by omega)
    · exact start 6 5 2 8 (base28_5 0) (by omega) (by omega)
    · exact start 8 6 2 8 (base28_6 0) (by omega) (by omega)
  · intro t
    have h := grow28 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make29 : claim 2 9 := by
  apply climb 2 9 4 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have := h11 rfl
    have cases : j=1 ∨ j=3 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl
    · exact start 6 1 2 9 (base29_1 0) (by omega) (by omega)
    · exact start 6 3 2 9 (base29_3 0) (by omega) (by omega)
    · exact start 6 5 2 9 (base29_5 0) (by omega) (by omega)
  · intro t
    have h := grow29 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make34 : claim 3 4 := by
  apply climb 3 4 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 3 4 (base34_1 0) (by omega) (by omega)
    · exact start 6 2 3 4 (base34_2 0) (by omega) (by omega)
    · exact start 6 3 3 4 (base34_3 0) (by omega) (by omega)
    · exact start 6 4 3 4 (base34_4 0) (by omega) (by omega)
  · intro t
    have h := grow34 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make35 : claim 3 5 := by
  apply climb 3 5 4 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 3 5 (base35_1 0) (by omega) (by omega)
    · exact start 6 2 3 5 (base35_2 0) (by omega) (by omega)
    · exact start 6 3 3 5 (base35_3 0) (by omega) (by omega)
    · exact start 6 4 3 5 (base35_4 0) (by omega) (by omega)
    · exact start 6 5 3 5 (base35_5 0) (by omega) (by omega)
  · intro t
    have h := grow35 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make37 : claim 3 7 := by
  apply climb 3 7 3 2 (by decide) (.inr ⟨rfl,by unfold special; decide⟩)
  · intro k j hk even hj lt small h11 good
    have := good (by unfold special; decide)
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 3 7 (base37_1 0) (by omega) (by omega)
    · exact start 6 2 3 7 (base37_2 0) (by omega) (by omega)
    · exact start 6 3 3 7 (base37_3 0) (by omega) (by omega)
    · exact start 6 4 3 7 (base37_4 0) (by omega) (by omega)
  · intro t
    have h := grow37 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make38 : claim 3 8 := by
  apply climb 3 8 4 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have := h11 rfl
    have cases : j=1 ∨ j=3 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl
    · exact start 6 1 3 8 (base38_1 0) (by omega) (by omega)
    · exact start 6 3 3 8 (base38_3 0) (by omega) (by omega)
    · exact start 6 5 3 8 (base38_5 0) (by omega) (by omega)
  · intro t
    have h := grow38 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make46 : claim 4 6 := by
  apply climb 4 6 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 4 6 (base46_1 0) (by omega) (by omega)
    · exact start 6 2 4 6 (base46_2 0) (by omega) (by omega)
    · exact start 6 3 4 6 (base46_3 0) (by omega) (by omega)
    · exact start 6 4 4 6 (base46_4 0) (by omega) (by omega)
  · intro t
    have h := grow46 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make47 : claim 4 7 := by
  apply climb 4 7 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have := h11 rfl
    have cases : j=1 ∨ j=3 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl
    · exact start 6 1 4 7 (base47_1 0) (by omega) (by omega)
    · exact start 6 3 4 7 (base47_3 0) (by omega) (by omega)
    · exact start 6 5 4 7 (base47_5 0) (by omega) (by omega)
  · intro t
    have h := grow47 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make49 : claim 4 9 := by
  apply climb 4 9 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 4 9 (base49_1 0) (by omega) (by omega)
    · exact start 6 2 4 9 (base49_2 0) (by omega) (by omega)
    · exact start 6 3 4 9 (base49_3 0) (by omega) (by omega)
    · exact start 6 4 4 9 (base49_4 0) (by omega) (by omega)
    · exact start 6 5 4 9 (base49_5 0) (by omega) (by omega)
    · exact start 8 6 4 9 (base49_6 0) (by omega) (by omega)
  · intro t
    have h := grow49 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make56 : claim 5 6 := by
  apply climb 5 6 4 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have := h11 rfl
    have cases : j=1 ∨ j=3 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl
    · exact start 6 1 5 6 (base56_1 0) (by omega) (by omega)
    · exact start 6 3 5 6 (base56_3 0) (by omega) (by omega)
    · exact start 6 5 5 6 (base56_5 0) (by omega) (by omega)
  · intro t
    have h := grow56 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make58 : claim 5 8 := by
  apply climb 5 8 6 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 5 8 (base58_1 0) (by omega) (by omega)
    · exact start 6 2 5 8 (base58_2 0) (by omega) (by omega)
    · exact start 6 3 5 8 (base58_3 0) (by omega) (by omega)
    · exact start 6 4 5 8 (base58_4 0) (by omega) (by omega)
    · exact start 6 5 5 8 (base58_5 0) (by omega) (by omega)
    · exact start 8 6 5 8 (base58_6 0) (by omega) (by omega)
    · exact start 8 7 5 8 (base58_7 0) (by omega) (by omega)
  · intro t
    have h := grow58 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make59 : claim 5 9 := by
  apply climb 5 9 3 2 (by decide) (.inr ⟨rfl,by unfold special; decide⟩)
  · intro k j hk even hj lt small h11 good
    have := good (by unfold special; decide)
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 5 9 (base59_1 0) (by omega) (by omega)
    · exact start 6 2 5 9 (base59_2 0) (by omega) (by omega)
    · exact start 6 3 5 9 (base59_3 0) (by omega) (by omega)
    · exact start 6 4 5 9 (base59_4 0) (by omega) (by omega)
  · intro t
    have h := grow59 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make67 : claim 6 7 := by
  apply climb 6 7 2 2 (by decide) (.inr ⟨rfl,by unfold special; decide⟩)
  · intro k j hk even hj lt small h11 good
    have := good (by unfold special; decide)
    have cases : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases cases with rfl|rfl|rfl
    · exact start 6 1 6 7 (base67_1 0) (by omega) (by omega)
    · exact start 6 2 6 7 (base67_2 0) (by omega) (by omega)
    · exact start 6 3 6 7 (base67_3 0) (by omega) (by omega)
  · intro t
    have h := grow67 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make68 : claim 6 8 := by
  apply climb 6 8 3 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact start 6 1 6 8 (base68_1 0) (by omega) (by omega)
    · exact start 6 2 6 8 (base68_2 0) (by omega) (by omega)
    · exact start 6 3 6 8 (base68_3 0) (by omega) (by omega)
    · exact start 6 4 6 8 (base68_4 0) (by omega) (by omega)
  · intro t
    have h := grow68 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make79 : claim 7 9 := by
  apply climb 7 9 4 2 (by decide) (.inr ⟨rfl,by unfold special; decide⟩)
  · intro k j hk even hj lt small h11 good
    have := good (by unfold special; decide)
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 7 9 (base79_1 0) (by omega) (by omega)
    · exact start 6 2 7 9 (base79_2 0) (by omega) (by omega)
    · exact start 6 3 7 9 (base79_3 0) (by omega) (by omega)
    · exact start 6 4 7 9 (base79_4 0) (by omega) (by omega)
    · exact start 8 5 7 9 (base79_5 0) (by omega) (by omega)
  · intro t
    have h := grow79 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem make89 : claim 8 9 := by
  apply climb 8 9 5 1 (by decide) (.inl rfl)
  · intro k j hk even hj lt small h11 good
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact start 6 1 8 9 (base89_1 0) (by omega) (by omega)
    · exact start 6 2 8 9 (base89_2 0) (by omega) (by omega)
    · exact start 6 3 8 9 (base89_3 0) (by omega) (by omega)
    · exact start 6 4 8 9 (base89_4 0) (by omega) (by omega)
    · exact start 6 5 8 9 (base89_5 0) (by omega) (by omega)
    · exact start 8 6 8 9 (base89_6 0) (by omega) (by omega)
  · intro t
    have h := grow89 t
    simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
    grind

private theorem choose (a b : Nat) (ha : 1 ≤ a) (hab : a<b) (hb : b≤9)
    (h3 : (a+b)%3 ≠ 0) : claim a b := by
  have cases : (a=1 ∧ b=3) ∨
      (a=1 ∧ b=4) ∨
      (a=1 ∧ b=6) ∨
      (a=1 ∧ b=7) ∨
      (a=1 ∧ b=9) ∨
      (a=2 ∧ b=3) ∨
      (a=2 ∧ b=5) ∨
      (a=2 ∧ b=6) ∨
      (a=2 ∧ b=8) ∨
      (a=2 ∧ b=9) ∨
      (a=3 ∧ b=4) ∨
      (a=3 ∧ b=5) ∨
      (a=3 ∧ b=7) ∨
      (a=3 ∧ b=8) ∨
      (a=4 ∧ b=6) ∨
      (a=4 ∧ b=7) ∨
      (a=4 ∧ b=9) ∨
      (a=5 ∧ b=6) ∨
      (a=5 ∧ b=8) ∨
      (a=5 ∧ b=9) ∨
      (a=6 ∧ b=7) ∨
      (a=6 ∧ b=8) ∨
      (a=7 ∧ b=9) ∨
      (a=8 ∧ b=9) := by
    revert h3 hb hab ha
    have finite : ∀ x y : Fin 10, 1 ≤ x.val → x.val < y.val → y.val ≤ 9 → (x.val+y.val)%3 ≠ 0 →
      (x.val=1 ∧ y.val=3) ∨
      (x.val=1 ∧ y.val=4) ∨
      (x.val=1 ∧ y.val=6) ∨
      (x.val=1 ∧ y.val=7) ∨
      (x.val=1 ∧ y.val=9) ∨
      (x.val=2 ∧ y.val=3) ∨
      (x.val=2 ∧ y.val=5) ∨
      (x.val=2 ∧ y.val=6) ∨
      (x.val=2 ∧ y.val=8) ∨
      (x.val=2 ∧ y.val=9) ∨
      (x.val=3 ∧ y.val=4) ∨
      (x.val=3 ∧ y.val=5) ∨
      (x.val=3 ∧ y.val=7) ∨
      (x.val=3 ∧ y.val=8) ∨
      (x.val=4 ∧ y.val=6) ∨
      (x.val=4 ∧ y.val=7) ∨
      (x.val=4 ∧ y.val=9) ∨
      (x.val=5 ∧ y.val=6) ∨
      (x.val=5 ∧ y.val=8) ∨
      (x.val=5 ∧ y.val=9) ∨
      (x.val=6 ∧ y.val=7) ∨
      (x.val=6 ∧ y.val=8) ∨
      (x.val=7 ∧ y.val=9) ∨
      (x.val=8 ∧ y.val=9) := by decide +kernel
    intro lo lt hi
    exact finite ⟨a,by omega⟩ ⟨b,by omega⟩ lo lt hi
  rcases cases with ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact make13
  · exact make14
  · exact make16
  · exact make17
  · exact make19
  · exact make23
  · exact make25
  · exact make26
  · exact make28
  · exact make29
  · exact make34
  · exact make35
  · exact make37
  · exact make38
  · exact make46
  · exact make47
  · exact make49
  · exact make56
  · exact make58
  · exact make59
  · exact make67
  · exact make68
  · exact make79
  · exact make89

end Pair

theorem pair (k j a b : Nat) (hk : 6 ≤ k) (even : k%2=0) (hj : 1 ≤ j) (lt : j < k)
    (ha : 1 ≤ a) (hab : a<b) (hb : b≤9) (h3 : (a+b)%3 ≠ 0)
    (h11 : a+b=11 → j%2=1) (good : Pair.special a b → j+1<k) :
    Path (10*10^k*(10^k+1)) (10^k+1) ((a*10^j+b)*(10^k+1)) :=
  Pair.choose a b ha hab hb h3 k j hk even hj lt h11 good

open Barrier

theorem Pair.bounds (j a b : Nat) (hj : 1 ≤ j) (ha : 1 ≤ a) (la : a ≤ 9) (lb : b ≤ 9) :
    10^j ≤ a*10^j+b ∧ a*10^j+b < 10^(j+1) := by
  have sj : 10 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
  have l := Nat.mul_le_mul_right (10^j) ha
  have h := Nat.mul_le_mul_right (10^j) la
  rw [Nat.one_mul] at l
  rw [Nat.pow_succ]
  omega

theorem Pair.flip (k j a b M : Nat) (hj : 1 ≤ j) (lt : j < k)
    (ha : 1 ≤ a) (la : a ≤ 9) (hb : 1 ≤ b) (lb : b ≤ 9)
    (cap : 10^k*(10^k+1) ≤ M) :
    Path M ((a*10^j+b)*(10^k+1)) ((b*10^j+a)*(10^k+1)) := by
  obtain ⟨l,h⟩ := bounds j a b hj ha la lb
  have top := Nat.pow_le_pow_right (by decide : 0<10) (show j+1 ≤ k by omega)
  have size : a*10^j+b < 10^k := Nat.lt_of_lt_of_le h top
  have size' := Nat.lt_of_lt_of_le (bounds j b a hj hb lb la).2 top
  have good : Good (10^k) (a*10^j+b) := by
    unfold Good; rw [Nat.div_eq_of_lt size]; omega
  have he : rev (j+1) (a*10^j+b) = b*10^j+a := by
    have rb : rev j b = b*10^(j-1) := by
      have hh := pad 1 (j-1) b (by omega)
      rw [show 1+(j-1)=j by omega] at hh
      simpa [rev,Nat.mod_eq_of_lt (by omega : b<10)] using hh
    have small : b < 10^j := by
      have : 10 ≤ 10^j := Nat.pow_le_pow_right (by decide : 0<10) hj
      omega
    rw [splitRev j 1 _ _ small,rb,show rev 1 a = a by simp [rev,Nat.mod_eq_of_lt (by omega : a<10)]]
    rw [Nat.mul_assoc,←Nat.pow_add,show j-1+1=j by omega]
  have step := liftRev (k:=k) (by omega) good l h
  rw [he] at step
  exact .cons (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt size)) cap) step
    (.stop (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt size')) cap))

theorem pairRev (k j a b : Nat) (hk : 6 ≤ k) (even : k%2=0) (hj : 1 ≤ j) (lt : j < k)
    (ha : 1 ≤ a) (hab : a<b) (hb : b≤9) (h3 : (a+b)%3 ≠ 0)
    (h11 : a+b=11 → j%2=1) (good : Pair.special a b → j+1<k) :
    Path (10*10^k*(10^k+1)) (10^k+1) ((b*10^j+a)*(10^k+1)) :=
  (pair k j a b hk even hj lt ha hab hb h3 h11 good).trans
    (Pair.flip _ _ _ _ _ hj lt ha (by omega) (by omega) hb (Nat.mul_le_mul_right _ (by omega)))

end Peak
