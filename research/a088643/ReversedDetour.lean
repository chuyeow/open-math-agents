import WindowSplice

namespace RocheRestart.ReversedDetour
open OMA.S_oeis_a088643 (row build next)

/-- The part of an alternating path appended after its first endpoint. -/
def pairs (a b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => pairs a b i ++ [b i, a (i+1)]

lemma pairs_mem (a b : ℕ → ℕ) (i z : ℕ) :
    z ∈ pairs a b i ↔ ∃ j < i, z = b j ∨ z = a (j+1) := by
  induction i with
  | zero => simp [pairs]
  | succ i ih =>
    simp only [pairs,List.mem_append,ih,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases e : j=i
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨j,by omega,h⟩

lemma pairs_tip (r : List ℕ) (a b : ℕ → ℕ) (i : ℕ) (start : r.getLast! = a 0) :
    (r ++ pairs a b i).getLast! = a i := by
  cases i with
  | zero => simpa [pairs] using start
  | succ i => simp [pairs]

/-- Certify a decision from the allowed prime sums and the current history. -/
lemma by_sum {N x y : ℕ} {r : List ℕ}
    (last : r.getLast! = x) (pos : 1 ≤ y) (lim : y < N) (free : y ∉ r)
    (edge : (x+y).Prime)
    (above : ∀ z, y < z → z < N → (x+z).Prime → z ∈ r) : next N r = some y := by
  apply next_of_largest pos lim free
  · simpa only [last,Nat.add_comm] using edge
  · intro z yz zn pr
    exact above z yz zn (by simpa only [last,Nat.add_comm] using pr)

lemma walk_pairs (N h : ℕ) (a b : ℕ → ℕ) (r : List ℕ)
    (step : ∀ i < h, let s := r ++ pairs a b i
      next N s = some (b i) ∧ next N (s++[b i]) = some (a (i+1))) :
    build N (2*h) r = r ++ pairs a b h := by
  induction h with
  | zero => simp [pairs,build]
  | succ h ih =>
    have prev := ih (fun i hi => step i (by omega))
    obtain ⟨one,two⟩ := step h (by omega)
    rw [show 2*(h+1)=2*h+2 by omega,build_add,prev]
    simp only [build,one,two,pairs]
    simp only [List.append_assoc,List.singleton_append]

/-- The largest three primes below twice the start, and the twin below the third. -/
structure Pattern (k h : ℕ) : Prop where
  pos : 1 ≤ k
  high : (2*k+4*h+17).Prime
  second : (2*k+4*h+11).Prime
  third : (2*k+2*h+5).Prime
  twin : (2*k+2*h+3).Prime
  exit : (2*k+3).Prime
  bound : ∀ u, u.Prime → u < 2*(k+2*h+10) →
    u ≤ 2*k+2*h+5 ∨ u=2*k+4*h+11 ∨ u=2*k+4*h+17

def bigBase (k h : ℕ) := [k+2*h+10,k+2*h+7,k+2*h+4,k+1,k+2*h+2,k+2*h+9,k+2*h+8,k+2*h+3]
def smallBase (k h : ℕ) := [k+2*h+7,k+2*h+4,k+1,k+2*h+2,k+3]

private lemma bound_at {k h x z : ℕ} (P : Pattern k h) (hx : x ≤ k+2*h+10)
    (hz : z < k+2*h+10) (pr : (x+z).Prime) :
    x+z ≤ 2*k+2*h+3 ∨ x+z = 2*k+2*h+5 ∨ x+z=2*k+4*h+11 ∨ x+z=2*k+4*h+17 := by
  have := P.bound _ pr (by omega)
  have odd := pr.eq_two_or_odd
  omega

/-- The large and small rows reach opposite ends of the same path. -/
private theorem openings {k h : ℕ} (hh : 1 ≤ h) (P : Pattern k h) :
    build (k+2*h+10) 7 [k+2*h+10] = bigBase k h ∧
    build (k+2*h+7) 4 [k+2*h+7] = smallBase k h := by
  have kp := P.pos
  have p := P.high
  have q := P.second
  have r := P.third
  have t := P.twin
  let N := k+2*h+10
  let M := k+2*h+7
  let common := [M,k+2*h+4,k+1,k+2*h+2]
  have maxstep {cap y : ℕ} {s : List ℕ} (lim : cap ≤ N)
      (xl : s.getLast! ≤ N) (yp : 1 ≤ y) (yc : y < cap) (free : y ∉ s)
      (edge : s.getLast! + y = 2*k+4*h+17 ∨ s.getLast! + y = 2*k+4*h+11 ∨
        s.getLast! + y = 2*k+2*h+5 ∨ s.getLast! + y = 2*k+2*h+3)
      (cover : ∀ z, y<z → z<cap → (s.getLast!+z ≤ 2*k+2*h+3 ∨
        s.getLast!+z=2*k+2*h+5 ∨ s.getLast!+z=2*k+4*h+11 ∨ s.getLast!+z=2*k+4*h+17) → z∈s) :
      next cap s=some y := by
    apply by_sum rfl yp yc free
    · rcases edge with e|e|e|e <;> rw [e] <;> assumption
    · intro z yz zc pr
      exact cover z yz zc (bound_at P xl (by omega) pr)
  have top : next N [N]=some M := by
    apply maxstep <;> simp [N,M] <;> omega
  have commonSteps (cap : ℕ) (extra : List ℕ)
      (side : (cap=N ∧ extra=[N]) ∨ (cap=M ∧ extra=[])) :
      let s := extra++[M]
      next cap s=some (k+2*h+4) ∧
      next cap (s++[k+2*h+4])=some (k+1) ∧
      next cap ((s++[k+2*h+4])++[k+1])=some (k+2*h+2) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp only <;> refine ⟨?_,?_,?_⟩ <;>
      apply maxstep <;> simp [N,M] <;> omega
  have more₁ : next N ([N]++common)=some (k+2*h+9) := by
    apply maxstep <;> simp [N,M,common] <;> omega
  have more₂ : next N (([N]++common)++[k+2*h+9])=some (k+2*h+8) := by
    apply maxstep <;> simp [N,M,common] <;> omega
  have more₃ : next N ((([N]++common)++[k+2*h+9])++[k+2*h+8])=some (k+2*h+3) := by
    apply maxstep <;> simp [N,M,common] <;> omega
  have smallLast : next M common=some (k+3) := by
    apply maxstep <;> simp [N,M,common] <;> omega
  obtain ⟨b₁,b₂,b₃⟩ := commonSteps N [N] (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨s₁,s₂,s₃⟩ := commonSteps M [] (Or.inr ⟨rfl,rfl⟩)
  constructor
  · change build N 7 [N]=_
    change next N ([N]++[M]++[k+2*h+4]++[k+1]++[k+2*h+2]) = _ at more₁
    change next N ([N]++[M]++[k+2*h+4]++[k+1]++[k+2*h+2]++[k+2*h+9]) = _ at more₂
    change next N ([N]++[M]++[k+2*h+4]++[k+1]++[k+2*h+2]++[k+2*h+9]++[k+2*h+8]) = _ at more₃
    simp only [build,top,b₁,b₂,b₃,more₁,more₂,more₃]
    rfl
  · change build M 4 [M]=_
    change next M ([M]++[k+2*h+4]++[k+1]++[k+2*h+2]) = _ at smallLast
    change next M [M] = _ at s₁
    change next M ([M]++[k+2*h+4]) = _ at s₂
    change next M ([M]++[k+2*h+4]++[k+1]) = _ at s₃
    simp only [build,s₁,s₂,s₃,smallLast]
    rfl
end RocheRestart.ReversedDetour

namespace RocheRestart.ReversedDetour
open OMA.S_oeis_a088643 (row build next)

def down (k h i : ℕ) := k+2*(h-i)+3
def up (k i : ℕ) := k+2+2*i
def backUp (k i : ℕ) := k+3+2*i
def backDown (k h i : ℕ) := k+2*(h-i)

def largeHist (k h i : ℕ) := bigBase k h ++ pairs (down k h) (up k) i
def smallHist (k h i : ℕ) := smallBase k h ++ pairs (backUp k) (backDown k h) i

private lemma largeMem {k h i z : ℕ} :
    z ∈ largeHist k h i ↔ z ∈ bigBase k h ∨ ∃ j < i, z=up k j ∨ z=down k h (j+1) := by
  simp [largeHist,pairs_mem]

private lemma smallMem {k h i z : ℕ} :
    z ∈ smallHist k h i ↔ z ∈ smallBase k h ∨ ∃ j < i, z=backDown k h j ∨ z=backUp k (j+1) := by
  simp [smallHist,pairs_mem]

private lemma largeTip (k h i : ℕ) : (largeHist k h i).getLast! = down k h i :=
  pairs_tip _ _ _ _ (by simp [bigBase,down])

private lemma smallTip (k h i : ℕ) : (smallHist k h i).getLast! = backUp k i :=
  pairs_tip _ _ _ _ (by simp [smallBase,backUp])

private theorem large_sweep {k h : ℕ} (P : Pattern k h) :
    build (k+2*h+10) (2*h) (bigBase k h) = largeHist k h h := by
  apply walk_pairs
  intro i ih
  change next _ (largeHist k h i) = some (up k i) ∧
    next _ (largeHist k h i++[up k i]) = some (down k h (i+1))
  have kp := P.pos
  have mem := mem_last_of_ne_nil (r:=largeHist k h i) (by simp [largeHist,bigBase])
  rw [largeTip] at mem
  constructor
  · apply by_sum (largeTip _ _ _) (by dsimp [up];omega) (by dsimp [up];omega)
    · simp only [largeMem,bigBase,List.mem_cons,List.not_mem_nil,or_false,not_or]
      constructor
      · dsimp [up];omega
      · rintro ⟨j,hj,hj'⟩; dsimp [up,down] at *; omega
    · convert P.third using 1; dsimp [up,down]; omega
    · intro z yz zn pr
      have ceiling := bound_at P (by dsimp [down];omega) zn pr
      apply largeMem.mpr
      left
      simp only [bigBase,List.mem_cons,List.not_mem_nil,or_false]
      dsimp [down,up] at *; omega
  · have last : (largeHist k h i++[up k i]).getLast! = up k i := by simp
    apply by_sum last (by dsimp [down];omega) (by dsimp [down];omega)
    · simp only [List.mem_append,largeMem,bigBase,List.mem_cons,List.not_mem_nil,or_false]
      rintro ((base|⟨j,hj,e⟩)|e) <;> dsimp [up,down] at * <;> omega
    · convert P.twin using 1; dsimp [up,down]; omega
    · intro z yz zn pr
      have ceiling := bound_at P (by dsimp [up];omega) zn pr
      have eq : z=down k h i := by dsimp [up,down] at *; omega
      exact List.mem_append_left _ (eq ▸ mem)

private theorem small_sweep {k h : ℕ} (P : Pattern k h) :
    build (k+2*h+7) (2*h) (smallBase k h) = smallHist k h h := by
  apply walk_pairs
  intro i ih
  change next _ (smallHist k h i) = some (backDown k h i) ∧
    next _ (smallHist k h i++[backDown k h i]) = some (backUp k (i+1))
  have kp := P.pos
  constructor
  · apply by_sum (smallTip _ _ _) (by dsimp [backDown];omega) (by dsimp [backDown];omega)
    · simp only [smallMem,smallBase,List.mem_cons,List.not_mem_nil,or_false]
      rintro (base|⟨j,hj,e⟩) <;> dsimp [backDown,backUp] at * <;> omega
    · convert P.twin using 1; dsimp [backDown,backUp]; omega
    · intro z yz zn pr
      have ceiling := bound_at P (by dsimp [backUp];omega) (by omega) pr
      have eq : z=k+2*(h-i)+2 := by dsimp [backUp,backDown] at *; omega
      apply smallMem.mpr
      by_cases zero : i=0
      · left; simp [smallBase];omega
      · right; exact ⟨i-1,by omega,Or.inl (by dsimp [backDown];omega)⟩
  · have last : (smallHist k h i++[backDown k h i]).getLast! = backDown k h i := by simp
    apply by_sum last (by dsimp [backUp];omega) (by dsimp [backUp];omega)
    · simp only [List.mem_append,smallMem,smallBase,List.mem_cons,List.not_mem_nil,or_false]
      rintro ((base|⟨j,hj,e⟩)|e) <;> dsimp [backDown,backUp] at * <;> omega
    · convert P.third using 1; dsimp [backDown,backUp]; omega
    · intro z yz zn pr
      have ceiling := bound_at P (by dsimp [backDown];omega) (by omega) pr
      dsimp [backUp,backDown] at *;omega

end RocheRestart.ReversedDetour

namespace RocheRestart.ReversedDetour
open OMA.S_oeis_a088643 (row build next)

private lemma large_end {k h z : ℕ} (hh : 1 ≤ h) :
    z ∈ largeHist k h h ↔ k<z ∧ z≤k+2*h+10 ∧ z≠k+2*h+5 ∧ z≠k+2*h+6 := by
  rw [largeMem]
  constructor
  · rintro (base|⟨j,jh,e⟩)
    · simp [bigBase] at base;omega
    · dsimp [up,down] at e;omega
  · intro hz
    by_cases base : z∈bigBase k h
    · exact Or.inl base
    right
    simp [bigBase] at base
    by_cases parity : (z-k)%2=0
    · exact ⟨(z-k-2)/2,by omega,Or.inl (by dsimp [up];omega)⟩
    · exact ⟨(k+2*h+1-z)/2,by omega,Or.inr (by dsimp [down];omega)⟩

private lemma small_end {k h z : ℕ} (hh : 1 ≤ h) :
    z ∈ smallHist k h h ↔ k<z ∧ z≤k+2*h+7 ∧ z≠k+2*h+5 ∧ z≠k+2*h+6 := by
  rw [smallMem]
  constructor
  · rintro (base|⟨j,jh,e⟩)
    · simp [smallBase] at base;omega
    · dsimp [backUp,backDown] at e;omega
  · intro hz
    by_cases base : z∈smallBase k h
    · exact Or.inl base
    right
    simp [smallBase] at base
    by_cases parity : (z-k)%2=0
    · exact ⟨(k+2*h-z)/2,by omega,Or.inl (by dsimp [backDown];omega)⟩
    · exact ⟨(z-k-5)/2,by omega,Or.inr (by dsimp [backUp];omega)⟩

/-- For this four-prime pattern the start and its smaller row traverse an
arbitrarily long part of the upper interval in opposite orders. They meet
at k with exactly two common upper entries still available. -/
theorem meeting {k h : ℕ} (hh : 1 ≤ h) (P : Pattern k h) :
    let N := k+2*h+10
    let M := k+2*h+7
    let X := build N (2*h+8) [N]
    let Y := build M (2*h+5) [M]
    X.getLast! = k ∧ Y.getLast! = k ∧
      left N X = Finset.Ico 1 k ∪ {k+2*h+5,k+2*h+6} ∧ left M Y = left N X := by
  let N := k+2*h+10
  let M := k+2*h+7
  obtain ⟨big,small⟩ := openings hh P
  have bigLast : (largeHist k h h).getLast! = k+3 := by rw [largeTip];simp [down]
  have smallLast : (smallHist k h h).getLast! = k+2*h+3 := by rw [smallTip];dsimp [backUp];omega
  have kp := P.pos
  have bstep : next N (largeHist k h h) = some k := by
    apply by_sum bigLast kp (by dsimp [N];omega) (by rw [large_end hh];omega)
    · convert P.exit using 1; omega
    · intro z kz zn pr
      have ceiling := bound_at P (by omega : k+3≤k+2*h+10) zn pr
      rw [large_end hh];dsimp [N] at *;omega
  have sstep : next M (smallHist k h h) = some k := by
    apply by_sum smallLast kp (by dsimp [M];omega) (by rw [small_end hh];omega)
    · convert P.twin using 1; omega
    · intro z kz zn pr
      have ceil := bound_at P (by omega : k+2*h+3≤k+2*h+10) (by dsimp [M] at zn;omega) pr
      rw [small_end hh];dsimp [M] at *;omega
  have bigHist : build N (2*h+8) [N]=largeHist k h h++[k] := by
    rw [show 2*h+8=7+2*h+1 by omega,build_add,build_add,big,large_sweep P]
    simp [build,bstep]
  have smallHist' : build M (2*h+5) [M]=smallHist k h h++[k] := by
    rw [show 2*h+5=4+2*h+1 by omega,build_add,build_add,small,small_sweep P]
    simp [build,sstep]
  change _ ∧ _ ∧ left N (build N _ [N]) = _ ∧ left M (build M _ [M]) = _
  rw [bigHist,smallHist']
  refine ⟨by simp,by simp,?_,?_⟩
  · ext z
    simp only [mem_left,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton,
      List.mem_append,List.mem_singleton,large_end hh]
    dsimp [N];omega
  · ext z
    simp only [mem_left,List.mem_append,List.mem_singleton,large_end hh,small_end hh]
    dsimp [N,M];omega

theorem reductions {k h : ℕ} (hh : 1 ≤ h) (P : Pattern k h) :
    let N := k+2*h+10
    let M := k+2*h+7
    (row N).toFinset = Finset.Icc 1 N ↔ (row M).toFinset = Finset.Icc 1 M := by
  let N := k+2*h+10
  let M := k+2*h+7
  obtain ⟨bigTip,smallTip,_,same⟩ := meeting hh P
  apply WindowSplice.complete_iff (by omega) (by omega)
  have eq := build_same_left (k+2) (n:=N) (k:=M)
    (mem_build (f:=2*h+8) (r:=[N]) (by simp))
    (mem_build (f:=2*h+5) (r:=[M]) (by simp)) same.symm (bigTip.trans smallTip.symm)
  rwa [←build_add,←build_add,show 2*h+8+(k+2)=N by dsimp [N];omega,
    show 2*h+5+(k+2)=M by dsimp [M];omega] at eq

#print axioms reductions
end RocheRestart.ReversedDetour

namespace RocheRestart.ReversedDetour
open OMA.S_oeis_a088643 (row build next)

/-- The two upper holes are collected immediately after the two walks meet.
For k at least two, the complete ordinary row k-1 is then replayed. -/
theorem restart {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (P : Pattern k h) :
    let N := k+2*h+10
    ∃ pre : List ℕ, (∀ z, z ∈ pre ↔ k ≤ z ∧ z ≤ N) ∧ row N = pre ++ row (k-1) := by
  let N := k+2*h+10
  let X := build N (2*h+8) [N]
  let a := k+2*h+5
  let b := k+2*h+6
  obtain ⟨tip,_,active,_⟩ := meeting hh P
  change X.getLast! = k at tip
  change left N X = Finset.Ico 1 k ∪ {a,b} at active
  have remaining {v : ℕ} (vp : 1≤v) (vn : v≤N) : v ∉ X ↔ v<k ∨ v=a ∨ v=b := by
    have state := (mem_left (r:=X) (v:=v) (n:=N)).symm
    rw [active] at state
    simp [vp,vn] at state
    tauto
  have an : a<N := by dsimp [a,N];omega
  have bn : b<N := by dsimp [b,N];omega
  have pa : (k+a).Prime := by convert P.third using 1;dsimp [a];omega
  have pb : (a+b).Prime := by convert P.second using 1;dsimp [a,b];omega
  have sa : next N X = some a := by
    apply by_sum tip (by dsimp [a];omega) an ((remaining (by dsimp [a];omega) an.le).mpr (by simp)) pa
    intro z az zn prime
    by_contra free
    have alt := (remaining (by omega) zn.le).mp free
    have odd := prime.eq_two_or_odd
    dsimp [a,b] at *;omega
  have sb : next N (X++[a]) = some b := by
    refine by_sum (x:=a) (by simp) (by dsimp [b];omega) bn ?_ pb ?_
    · have free := (remaining (by dsimp [b];omega) bn.le).mpr (by simp)
      simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨free,by dsimp [a,b];omega⟩
    · intro z bz zn prime
      apply List.mem_append_left
      by_contra free
      have alt := (remaining (by omega) zn.le).mp free
      dsimp [a,b] at *;omega
  let pre := (X++[a])++[b]
  have covers (z) : z ∈ pre ↔ k≤z ∧ z≤N := by
    simp only [pre,List.mem_append,List.mem_singleton]
    have bounds := build_bounds (r:=[N]) (n:=N) (f:=2*h+8) (by simp [N]) z
    change z ∈ X → 1 ≤ z ∧ z ≤ N at bounds
    have ak : k ≤ a := by dsimp [a];omega
    have bk : k ≤ b := by dsimp [b];omega
    constructor
    · rintro ((mem|rfl)|rfl)
      · obtain ⟨pos,hi⟩ := bounds mem
        refine ⟨?_,hi⟩
        by_contra! low
        exact ((remaining pos hi).mpr (Or.inl low)) mem
      · exact ⟨ak,an.le⟩
      · exact ⟨bk,bn.le⟩
    · rintro ⟨lo,hi⟩
      by_cases present : z ∈ X
      · exact Or.inl (Or.inl present)
      · rcases (remaining (by omega) hi).mp present with low|eq|eq
        · omega
        · exact Or.inl (Or.inr eq)
        · exact Or.inr eq
  have last : next N pre = some (k-1) := by
    apply by_sum (x:=b) (by simp [pre]) (by omega) (by dsimp [N];omega)
      (by rw [covers];omega)
    · convert P.third using 1;dsimp [b];omega
    · intro z kz zn _
      exact (covers z).mpr ⟨by omega,zn.le⟩
  refine ⟨pre,covers,row_restart (n:=N) (k:=k-1) (by dsimp [N];omega)
    (fun z => (covers z).trans (by omega)) ?_⟩
  rw [show N-(k-1)=(2*h+8)+3 by dsimp [N];omega,build_add]
  change build N 3 X=pre++[k-1]
  simp only [build,sa,sb]
  change (match next N pre with | none => pre | some m => pre++[m]) = _
  simp [last]

#print axioms restart
end RocheRestart.ReversedDetour

namespace RocheRestart.ReversedDetour
open OMA.S_oeis_a088643 (row)

/-- It suffices to prove the other starts under ordinary strong induction. -/
theorem original_iff_remaining :
    (type_of% @OMA.S_oeis_a088643.main) ↔
    ∀ n : ℕ, 1 ≤ n →
      (∀ k h, 2 ≤ k → 1 ≤ h → Pattern k h → n ≠ k+2*h+10) →
      (∀ m < n, 1 ≤ m → (row m).toFinset = Finset.Icc 1 m) →
      (row n).toFinset = Finset.Icc 1 n := by
  constructor
  · exact fun allRows n hn _ _ => allRows n hn
  · intro remaining n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro pos
      by_cases other : ∀ k h, 2 ≤ k → 1 ≤ h → Pattern k h → n ≠ k+2*h+10
      · exact remaining n pos other ih
      · push Not at other
        obtain ⟨k,h,hk,hh,P,rfl⟩ := other
        obtain ⟨pre,covered,eq⟩ := restart hk hh P
        have smaller := ih (k-1) (by omega) (by omega)
        rw [eq,List.toFinset_append,smaller]
        ext z
        simp only [Finset.mem_union,List.mem_toFinset,covered,Finset.mem_Icc]
        omega

theorem pattern275 : Pattern 253 6 := by
  constructor <;> try norm_num
  intro u pr hi
  by_cases low : u ≤ 523
  · exact Or.inl low
  · interval_cases u <;> norm_num at *

theorem restart275 : ∃ pre : List ℕ,
    (∀ z, z ∈ pre ↔ 253 ≤ z ∧ z ≤ 275) ∧ row 275 = pre ++ row 252 :=
  restart (by decide) (by decide) pattern275

theorem pattern1250266 : Pattern 1250180 38 := by
  constructor <;> try norm_num
  intro u pr hi
  by_cases low : u ≤ 2500441
  · exact Or.inl low
  · interval_cases u <;> norm_num at *

theorem restart1250266 : ∃ pre : List ℕ,
    (∀ z, z ∈ pre ↔ 1250180 ≤ z ∧ z ≤ 1250266) ∧ row 1250266 = pre ++ row 1250179 :=
  restart (by decide) (by decide) pattern1250266

#print axioms original_iff_remaining
#print axioms restart1250266
end RocheRestart.ReversedDetour
