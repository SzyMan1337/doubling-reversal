module

public import Peak.Nested

@[expose] public section

namespace Peak.NestedSix
open Barrier

set_option maxRecDepth 10000
set_option maxHeartbeats 700000

-- Earlier gates are impossible on one side or the other. The prefix set is
-- closed under predecessors. The suffix set is closed only for moves whose
-- result is still divisible by 1000001, as guaranteed by lastGateTrace.
def prefixes : Cut := (
    [1090048215109, 1390137915139, 1491439965149, 1510048362151, 1510135927651, 1512638400151,
     1567295310151, 1610497477661, 1610599477361, 1637749950161, 1667747940161, 1810130340181,
     1810430310181, 1910140440191, 1910440410191, 2030086725203, 2035581720203, 2180096430218,
     2230099945723, 2235594990223, 2630260680263, 2780275830278, 2830280880283, 2982879930298,
     3020271855302, 3025276800302, 3170341455317, 3220994955322, 3275499900322, 3620860620362,
     3820880820382, 4060173450406, 4360192860436, 4460199891446, 5070502170507, 5170512270517,
     5260521360526, 5270522370527, 5370532470537, 5450241075545, 5455701420545, 5475289917547,
     5528369760557, 5560551660556, 5570002913657, 5570181420557, 5570552670557, 5570556746387,
     5660561760566, 5670562770567, 5770572870577, 5870582970587, 5965759860596, 6040543710604,
     6250631250625, 6340682910634, 6441989910644, 6550661550655, 6650671650665, 6950689575695,
     7050712050705, 7135541430713, 7150722150715, 7250732250725, 7350742350735, 7457199825745,
     7550241810755, 7550679638255, 7550762550755, 7563192000755, 7650772650765, 7750782750775,
     7836476550755, 7850792850785, 8120346900812, 8720385720872, 8920399782892, 9015128400901,
     9315197310931, 9415699341941, 10900482151090, 13901379151390, 14914399651490,
     15100483621510, 15101359276510, 15126384001510, 15672953101510] : List Nat).map fun x =>
  ⟨x,if x < 10^13 then 13 else 14,0,0,0,0,0,0⟩

def suffixes : List Nat :=
    [90009090009, 180018180018, 270027270027, 360036360036, 450045450045, 540054540054,
     630063630063, 720072720072, 810081810081, 900090900090, 1080109080108, 1210122210121,
     1230124230123, 1260127260126, 1270128270127, 1350136350135, 1370138370137, 1440145440144,
     1610162610161, 1620163620162, 1800181800180, 2160218160216, 2230225230223, 2250227250225,
     2340236340234, 2420244420242, 2460248460246, 2520254520252, 2540256540254, 2610263610261,
     2700272700270, 2740276740274, 2880290880288, 2940296940294, 3210324210321, 3220325220322,
     3240327240324, 3600363600360, 4050409050405, 4230427230423, 4320436320432, 4410445410441,
     4460450460446, 4500454500450, 4520456520452, 4680472680468, 4720476720472, 4840488840484,
     4920496920492, 5040509040504, 5080513080508, 5220527220522, 5310536310531, 5400545400540,
     5480553480548, 5760581760576, 5880593880588, 6120618120612, 6210627210621, 6420648420642,
     6440650440644, 6480654480648, 7200727200720, 7210728210721, 7310738310731, 8010809010801,
     8100818100810, 8460854460846, 8640872640864, 8820890820882, 8920900920892, 9000909000900,
     9040913040904, 9360945360936, 9440953440944, 9680977680968, 9840993840984, 10081018081008,
     10161026161016, 10441054441044, 10621072621062, 10801090801080, 10961106961096,
     11521163521152, 11761187761176, 12101222101210, 12241236241224, 12301242301230,
     12421254421242, 12701282701270, 12841296841284, 12881300881288, 12901302901290,
     12961308961296, 13501363501350, 13701383701370, 13901403901390, 14401454401440,
     14421456421442, 14621476621462, 14901504901490, 15901605901590, 16021618021602,
     16101626101610]
private def flipAt (x w : Nat) : Op := .r ⟨x,w,0,0,0,0,0,0⟩

theorem upperBound : Path 16104974776610 1 10001010001 :=
  (checked (num 0) (num 16104974776610) (num 1) (num 10001010001)
    [.d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, .d, flipAt 65536 5, .d, .d, .d,
     .d, .d, .d, .d, .d, .d, flipAt 32540672 8, .d, flipAt 55209046 8, .d, .d, .d, flipAt
     512722040 9, .d, .d, .d, flipAt 321817720 9, .d, flipAt 55436246 8, .d, .d, flipAt
     257053820 9, .d, flipAt 56701504 8, .d, .d, .d, flipAt 324086120 9, .d, .d, .d, .d, .d,
     flipAt 693773536 9, .d, .d, .d, .d, flipAt 10166038336 11, .d, .d, .d, flipAt 507064528808
     12, .d, flipAt 1617650921410 13, .d, .d, .d, .d, .d, flipAt 4521298149152 13, .d, flipAt
     5038837842508 13, .d, flipAt 16104974776610 14, flipAt 1667747940161 13, .d, .d, flipAt
     6441989910644 13, .d, flipAt 8920399782892 13, .d, flipAt 5965759860596 13, .d, flipAt
     13901379151390 14, flipAt 9315197310931 13, .d, .d, flipAt 5560551660556 13, .d, flipAt
     13101323101310 14, .d, .d, flipAt 5240529240524 13, .d, flipAt 8500858500850 13, flipAt
     580058580058 12, .d, .d, .d, flipAt 6800686800680 13, .d, flipAt 1720173720172 13, .d,
     flipAt 5420547420542 13, .d, flipAt 4900494900490 13, .d, .d, .d, flipAt 7520759520752 13,
     .d, flipAt 5140519140514 13, .d, flipAt 8300838300830 13, .d, .d, flipAt 1520153520152 13,
     .d, flipAt 5020507020502 13, .d, flipAt 4100414100410 13, .d, .d, flipAt 560056560056 12,
     .d, .d, .d, flipAt 5200525200520 13, .d, .d, flipAt 1000101000100 13]
    (by decide +kernel) 0).plain

private def nextOK (y : Nat) : Bool :=
  decide (16104974776610 ≤ y) || decide (y%1000001 ≠ 0) || suffixes.contains y

private def width (x : Nat) : Nat :=
  if x < 10^11 then 10 else if x < 10^12 then 11 else if x < 10^13 then 12 else 13

private theorem closed : suffixes.all (fun x =>
    decide (10^(width x) ≤ x) && decide (x < 10^(width x+1)) &&
    nextOK (2*x) && nextOK (rev (width x+1) x)) = true := by decide +kernel

private theorem keep {x y : Nat} (h : x ∈ suffixes) (s : Step x (y*1000001))
    (l : y ≤ 16104958) : y*1000001 ∈ suffixes := by
  have c := List.all_eq_true.mp closed x h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨lo,hi⟩,d⟩,r⟩ := c
  have ok : nextOK (y*1000001) = true := by
    rcases s with eq|⟨w,a,b,eq⟩
    · rw [eq]; exact d
    · rw [uniqueWidth a b lo hi] at eq
      rw [eq]; exact r
  simp only [nextOK,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
  exact ok.resolve_left (by omega)

private theorem stays {x y : Nat} (t : Trace 1000001 16104958 x y)
    (hx : x*1000001 ∈ suffixes) : y*1000001 ∈ suffixes := by
  induction t with
  | stop => exact hx
  | @cons x y z _ _ s rest ih =>
    have ly : y ≤ 16104958 := by cases rest <;> assumption
    exact ih (keep hx s ly)

private theorem before : prefixes.all (fun p =>
    (num 1).lt p.val && backwardTest prefixes (num 16104974776610) p) = true := by
  decide +kernel

private theorem cover : (List.range 21).all (fun i =>
    find prefixes (num ((10001*(605+10*i))*1000001)) ||
    suffixes.contains (2*(10001*(605+10*i))*1000001)) = true := by decide +kernel

theorem lowerBound (M : Nat) (p : Path M 1 10001010001) : 16104974776610 ≤ M := by
  apply Nat.le_of_not_gt
  intro small
  have h : Path 16104974776609 1 (10001*(10^6+1)) := p.mono (by omega)
  obtain ⟨q,g,l,nr,t⟩ := lastGateTrace 6 10001 16104958 _ (by decide) (by decide)
    (by decide) (by decide) h
  have dvd : 10001 ∣ 2*q := innerDvd 4 _ _ (by decide) (by decide) t.plain
  obtain ⟨a,rfl⟩ := (show Nat.Coprime 10001 2 by decide).dvd_of_dvd_mul_left dvd
  obtain ⟨ge,last,_⟩ := g
  change (10001*a*1000001)%10=5 at last
  rw [Nat.mul_mod, Nat.mul_mod 10001, show 10001%10=1 by decide,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod,Nat.mod_mod] at last
  let i := (a-605)/10
  have i21 : i < 21 := by unfold i; omega
  have eq : a = 605+10*i := by unfold i; omega
  rw [eq] at nr t
  have c := List.all_eq_true.mp cover i (List.mem_range.mpr i21)
  simp only [Bool.or_eq_true,List.contains_iff_mem] at c
  rcases c with b|f
  · have pre := before
    simp only [List.all_eq_true,Bool.and_eq_true] at pre
    have bi := member b 0
    rw [num_at] at bi
    have back := backValid (C:=prefixes) (M:=num 16104974776610) (fun p hp => (pre p hp).2) 0
    rw [num_at] at back
    apply nr
    refine ⟨inside prefixes 0,.inl ⟨bi,?_,back⟩⟩
    rintro ⟨v,hv,e⟩
    have := Q.less (pre v hv).1 0
    rw [num_at,e] at this
    omega
  · have absent : suffixes.contains (10001*1000001) = false := by decide +kernel
    have hit := List.contains_iff_mem.mpr (stays t f)
    rw [absent] at hit
    exact Bool.noConfusion hit

end Peak.NestedSix
