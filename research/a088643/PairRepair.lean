import StablePairs

namespace RocheRestart.PairRepair
open RocheRestart.StablePairs (Paired Favorite)

def countParity (s : Finset ℕ) (r : ℕ) := (s.filter fun x => x%2=r).card

lemma count_insert {s : Finset ℕ} {x : ℕ} (fresh : x∉s) (r : ℕ) :
    countParity (insert x s) r = countParity s r + if x%2=r then 1 else 0 := by
  unfold countParity
  rw [Finset.filter_insert]
  by_cases h : x%2=r <;> simp [h,fresh]

lemma count_erase {s : Finset ℕ} {x : ℕ} (mem : x∈s) (r : ℕ) :
    countParity (s.erase x) r + (if x%2=r then 1 else 0) = countParity s r := by
  simpa [Finset.insert_erase mem] using
    (count_insert (s:=s.erase x) (x:=x) (Finset.notMem_erase _ _) r).symm

def debt (missing upper : Finset ℕ) (r : ℕ) :=
  countParity missing r + countParity upper (1-r)

def Absorbs (base : Finset ℕ) (d : ℕ) (floor : ℕ := 0) : Prop :=
  ∀ missing ⊆ base, (∀ z ∈ missing, floor < z) → countParity missing 0=countParity missing 1 →
    countParity missing 0≤d → Paired (base \ missing)

private lemma cross_parity {x y : ℕ} (yp : 1≤y) (xy : y<x) (e : (x+y).Prime) :
    y%2=1-x%2 := by have := e.eq_two_or_odd;omega

private lemma low_choice {base missing upper : Finset ℕ} {d x floor : ℕ}
    (pos : ∀ u∈base, 1≤u) (higher : ∀ u∈base, u<x) (xm : x∈upper)
    (bounds : ∀ r≤1, debt missing upper r ≤ d)
    (supply : d ≤ (base.filter fun y => floor < y ∧ (x+y).Prime).card) :
    ∃ y ∈ base \ missing, floor < y ∧ (x+y).Prime := by
  let b := 1-x%2
  have l := bounds b (by dsimp [b];omega)
  have count := count_erase xm (1-b)
  have par : x%2=1-b := by dsimp [b];omega
  rw [if_pos par] at count
  have strict : countParity missing b < d := by unfold debt at l;omega
  by_contra! bad
  have incl : base.filter (fun y => floor < y ∧ (x+y).Prime) ⊆ missing.filter (fun y => y%2=b) := by
    intro y m
    obtain ⟨ym,above,e⟩ := Finset.mem_filter.mp m
    have miss : y ∈ missing := by
      by_contra n
      exact bad y (Finset.mem_sdiff.mpr ⟨ym,n⟩) above e
    exact Finset.mem_filter.mpr ⟨miss,cross_parity (pos _ ym) (higher _ ym) e⟩
  have := Finset.card_le_card incl
  change (missing.filter fun y => y%2=b).card < d at strict
  omega

/-- Moving an upper singleton to a lower partner transfers its missing slot
to the lower set. Pairing two upper singletons cancels one slot on each side. -/
theorem absorb_upper (base : Finset ℕ) (d floor : ℕ) (finish : Absorbs base d floor)
    (pos : ∀ u ∈ base, 1 ≤ u) (upper missing : Finset ℕ) (sub : missing ⊆ base)
    (protectedLow : ∀ i ∈ missing, floor < i)
    (high : ∀ x ∈ upper, ∀ u ∈ base, u<x) (up : ∀ x ∈ upper, 1≤x)
    (supply : ∀ x ∈ upper, d ≤ (base.filter fun y => floor < y ∧ (x+y).Prime).card)
    (equal : debt missing upper 0 = debt missing upper 1) (budget : debt missing upper 0 ≤ d) :
    Paired ((base \ missing) ∪ upper) := by
  induction upper using Finset.strongInductionOn generalizing missing with
  | _ upper ih =>
    rcases upper.eq_empty_or_nonempty with rfl|nonempty
    · simpa [debt,countParity] using finish missing sub protectedLow (by simpa [debt,countParity] using equal)
        (by simpa [debt,countParity] using budget)
    let x := upper.max' nonempty
    have xm : x∈upper := upper.max'_mem nonempty
    let S := (base \ missing) ∪ upper
    have xS : x∈S := Finset.mem_union_right _ xm
    have maxX {y} (m : y∈S) : y≤x := by
      rcases Finset.mem_union.mp m with m|m
      · exact (high x xm _ (Finset.mem_sdiff.mp m).1).le
      · exact upper.le_max' _ m
    have bounds (r) (hr : r≤1) : debt missing upper r≤d := by
      rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> omega
    obtain ⟨z,zm,zg,ze⟩ := low_choice pos (high _ xm) xm bounds (supply _ xm)
    let options := (S.erase x).filter fun u => (x+u).Prime
    have optionsLive : options.Nonempty :=
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(high _ xm _ (Finset.mem_sdiff.mp zm).1).ne,
        Finset.mem_union_left _ zm⟩,ze⟩⟩
    have zOption : z∈options := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(high _ xm _ (Finset.mem_sdiff.mp zm).1).ne,Finset.mem_union_left _ zm⟩,ze⟩
    let y := options.max' optionsLive
    have yg : floor < y := zg.trans_le (options.le_max' _ zOption)
    obtain ⟨ye,yprime⟩ := Finset.mem_filter.mp (options.max'_mem optionsLive)
    change y ∈ S.erase x at ye
    change (x+y).Prime at yprime
    obtain ⟨ne,ym⟩ := Finset.mem_erase.mp ye
    have xy : y<x := lt_of_le_of_ne (maxX ym) ne
    have yp : 1≤y := by
      rcases Finset.mem_union.mp ym with m|m
      · exact pos _ (Finset.mem_sdiff.mp m).1
      · exact up _ m
    have par := cross_parity yp xy yprime
    let R := (S.erase x).erase y
    have subset : R ⊆ S.erase x := Finset.erase_subset _ _
    have assemble (rest : Paired R) : Paired S := by
      have eq : insert x (insert y R) = S := by unfold R;rw [Finset.insert_erase ye,Finset.insert_erase xS]
      rw [←eq]
      apply Paired.pair xy (Finset.notMem_erase _ _) _ yprime _ rest
      · intro w wm
        obtain ⟨wx,ws⟩ := Finset.mem_erase.mp (subset wm)
        exact lt_of_le_of_ne (maxX ws) wx
      · intro w wm prime
        exact options.le_max' _ (Finset.mem_filter.mpr ⟨subset wm,prime⟩)
    have nxBase : x ∉ base := fun m => (Nat.lt_irrefl _) (high _ xm _ m)
    have ex0 := count_erase xm 0
    have ex1 := count_erase xm 1
    apply assemble
    by_cases uy : y∈upper
    · let smaller := (upper.erase x).erase y
      have subU : smaller ⊆ upper := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have ltU : smaller ⊂ upper := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset xm)
      have yold := Finset.mem_erase.mpr ⟨ne,uy⟩
      have ey0 := count_erase yold 0
      have ey1 := count_erase yold 1
      have nyBase : y ∉ base := fun m => (Nat.lt_irrefl _) (high _ uy _ m)
      have eq : R=(base \ missing) ∪ smaller := by
        ext w
        simp only [R,S,smaller,Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
        grind
      rw [eq]
      apply ih smaller ltU missing sub protectedLow (fun _ m => high _ (subU m))
        (fun _ m => up _ (subU m)) (fun _ m => supply _ (subU m))
      all_goals
        simp only [debt,Nat.sub_zero,Nat.sub_self,smaller] at *
        by_cases e : x%2=0 <;> split_ifs at * <;> omega
    · obtain ⟨yb,yn⟩ := Finset.mem_sdiff.mp ((Finset.mem_union.mp ym).resolve_right uy)
      have inc0 := count_insert yn 0
      have inc1 := count_insert yn 1
      have subU := Finset.erase_subset x upper
      have eq : R=(base \ insert y missing) ∪ upper.erase x := by
        ext w
        simp only [R,S,Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert]
        grind
      rw [eq]
      apply ih _ (Finset.erase_ssubset xm) (insert y missing) (Finset.insert_subset yb sub)
        (fun i m => (Finset.mem_insert.mp m).elim (fun e => e ▸ yg) (protectedLow i))
        (fun _ m => high _ (subU m)) (fun _ m => up _ (subU m)) (fun _ m => supply _ (subU m))
      all_goals
        simp only [debt,Nat.sub_zero,Nat.sub_self] at *
        by_cases e : x%2=0 <;> split_ifs at * <;> omega

#print axioms absorb_upper

/-- Pairs of maximal prime sum can be restored in any order, even across
larger surviving singletons. -/
theorem restore_pairs {n p : ℕ} (prime : p.Prime) (odd : p%2=1)
    (cap : ∀ q, q.Prime → q<2*n → q≤p)
    (r : Finset ℕ) (good : Paired r) (rb : ∀ i∈r, i≤n)
    (t : Finset ℕ) (disjoint : Disjoint r t)
    (upper : ∀ i∈t, i≤n ∧ i≤p) (closed : ∀ i∈t, p-i∈t) :
    Paired (r ∪ t) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|nonempty
    · simpa using good
    let x := t.max' nonempty
    let y := p-x
    have xm : x∈t := t.max'_mem nonempty
    have ym : y∈t := closed _ xm
    have back : p-y=x := by dsimp [y];have := (upper _ xm).2;omega
    have sum : x+y=p := by dsimp [y];have := (upper _ xm).2;omega
    have le := t.le_max' _ ym
    have xy : y<x := by change y≤x at le;omega
    let newT := (t.erase x).erase y
    have subT : newT⊆t := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have ltT : newT⊂t := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset xm)
    have keep : Paired (r ∪ newT) := by
      apply ih newT ltT (disjoint.mono_right subT) (fun i m => upper i (subT m))
      intro i m
      obtain ⟨iy,ix,im⟩ := Finset.mem_erase.mp m |>.imp_right Finset.mem_erase.mp
      have ip := (upper _ im).2
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,closed _ im⟩⟩
    have eq : insert x (insert y (r ∪ newT))=r ∪ t := by
      ext w
      simp only [newT,Finset.mem_insert,Finset.mem_erase,Finset.mem_union]
      grind
    rw [←eq]
    apply StablePairs.add_mutual keep _ _ xy
    · simp only [Finset.mem_union,not_or]
      exact ⟨fun m => Finset.disjoint_left.mp disjoint m xm,by simp [newT]⟩
    · simp only [Finset.mem_union,not_or]
      exact ⟨fun m => Finset.disjoint_left.mp disjoint m ym,by simp [newT]⟩
    · rwa [sum]
    · rw [eq]
      intro w wm ne edge
      have wb : w≤n := (Finset.mem_union.mp wm).elim (rb _) (fun m => (upper _ m).1)
      have xb := (upper _ xm).1
      have := cap _ edge (by omega)
      omega
    · rw [eq]
      intro w wm ne edge
      have wb : w≤n := (Finset.mem_union.mp wm).elim (rb _) (fun m => (upper _ m).1)
      have yb := (upper _ ym).1
      have := cap _ edge (by omega)
      omega

lemma count_diff {a b : Finset ℕ} (sub : b⊆a) (r : ℕ) :
    countParity (a \ b) r + countParity b r = countParity a r := by
  unfold countParity
  have eq : (a \ b).filter (fun x => x%2=r) =
      a.filter (fun x => x%2=r) \ b.filter (fun x => x%2=r) := by ext x;simp;tauto
  rw [eq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ sub)

lemma count_union {a b : Finset ℕ} (dj : Disjoint a b) (r : ℕ) :
    countParity (a ∪ b) r = countParity a r + countParity b r := by
  unfold countParity
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma paired_balanced {s : Finset ℕ} (good : Paired s) (pos : ∀ x∈s, 1≤x) :
    countParity s 0=countParity s 1 := by
  induction good with
  | empty => simp [countParity]
  | @pair s x y xy fresh top edge best rest ih =>
    have yPos := pos y (by simp)
    have par := cross_parity yPos xy edge
    have xn : x∉insert y s := by
      intro m
      rcases Finset.mem_insert.mp m with e|m
      · omega
      · exact (Nat.lt_irrefl x) (top x m)
    have tail := ih (fun i m => pos i (by simp [m]))
    rw [count_insert xn,count_insert xn,count_insert fresh,count_insert fresh]
    split_ifs <;> omega

#print axioms restore_pairs

/-- Pass robustness against balanced deletions from a lower interval to the
whole interval. A maximal prime pairs the untouched upper entries, and each
upper entry only needs d possible partners in the lower interval. -/
theorem extend_absorber {a n d floor : ℕ} (start : a=1 ∨ a=2) (hn : 2≤n)
    (par : n%2≠a%2)
    (finish : Absorbs (Finset.Icc a (topPrime n-n-1)) d floor)
    (supply : ∀ x ∈ Finset.Icc (topPrime n-n) n,
      d ≤ ((Finset.Icc a (topPrime n-n-1)).filter fun y => floor < y ∧ (x+y).Prime).card) :
    Absorbs (Finset.Icc a n) d floor := by
  obtain ⟨np,pn,pr,cap⟩ := topPrime_spec n hn
  let p := topPrime n
  let l := p-n
  let B := Finset.Icc a (l-1)
  let W := Finset.Icc l n
  let V := Finset.Icc a n
  have po : p%2=1 := by have := pr.eq_two_or_odd;dsimp [p];omega
  have al : a≤l := by dsimp [l,p];rcases start with e|e <;> omega
  have ln : l<n := by dsimp [l,p];omega
  have eqN : n+l=p := by dsimp [l,p];omega
  have ap : 1≤a := by rcases start with e|e <;> omega
  have partition : V=B ∪ W := by
    ext z;simp only [V,B,W,Finset.mem_union,Finset.mem_Icc];omega
  have reflect {i} (wm : i∈W) : p-i∈W ∧ p-(p-i)=i ∧ i≤p ∧ (p-i)%2=1-i%2 := by
    obtain ⟨low,hi⟩ := Finset.mem_Icc.mp wm
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega,by omega⟩
  have bw : Disjoint B W := by
    apply Finset.disjoint_left.mpr
    intro i im jm
    have hi := (Finset.mem_Icc.mp im).2
    have lo := (Finset.mem_Icc.mp jm).1
    omega
  have posB (i) (m : i∈B) := ap.trans (Finset.mem_Icc.mp m).1
  have posV (i) (m : i∈V) := ap.trans (Finset.mem_Icc.mp m).1
  have equalB := paired_balanced (StablePairs.interval_paired a start (l-1) (by omega)) posB
  have equalV := paired_balanced (StablePairs.interval_paired a start n par) posV
  change countParity B 0=countParity B 1 at equalB
  change countParity V 0=countParity V 1 at equalV
  intro M sub protectedLow balanced size
  let D := M ∩ B
  let U := W.filter fun x => x∉M ∧ p-x∈M
  let T := W.filter fun x => x∉M ∧ p-x∉M
  let R := (B \ D) ∪ U
  have ds : D⊆B := Finset.inter_subset_right
  have us : U⊆W := Finset.filter_subset _ _
  have ts : T⊆W := Finset.filter_subset _ _
  have data : V \ M=R ∪ T := by
    ext w
    simp only [partition,R,T,U,D,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_filter]
    tauto
  have dj : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro w r t
    rcases Finset.mem_union.mp r with b|u
    · exact Finset.disjoint_left.mp bw (Finset.mem_sdiff.mp b).1 (ts t)
    · exact (Finset.mem_filter.mp t).2.2 (Finset.mem_filter.mp u).2.2
  have close {i} (m : i∈T) : p-i∈T := by
    obtain ⟨wm,notI,notR⟩ := Finset.mem_filter.mp m
    obtain ⟨rw,inv,_,_⟩ := reflect wm
    exact Finset.mem_filter.mpr ⟨rw,notR,by rwa [inv]⟩
  have lim {i} (m : i∈R ∪ T) : i∈V := (Finset.mem_sdiff.mp (data ▸ m)).1
  have aligned : Paired T := by
    simpa using restore_pairs pr po cap ∅ Paired.empty (by simp) T (by simp)
      (fun i m => ⟨(Finset.mem_Icc.mp (ts m)).2,(reflect (ts m)).2.2.1⟩) (fun _ m => close m)
  have equalT := paired_balanced aligned (fun i m => posV i (lim (Finset.mem_union_right _ m)))
  have both (r) := count_diff sub r
  have total0 := both 0
  have total1 := both 1
  change countParity (V \ M) 0 + countParity M 0=countParity V 0 at total0
  change countParity (V \ M) 1 + countParity M 1=countParity V 1 at total1
  rw [data,count_union dj] at total0 total1
  have bb : Disjoint (B \ D) U := bw.mono Finset.sdiff_subset us
  have co (r) : countParity R r = _ := count_union bb r
  have r0 := co 0
  have r1 := co 1
  have b0 := count_diff ds 0
  have b1 := count_diff ds 1
  have debtEq : debt D U 0=debt D U 1 := by
    simp only [debt,Nat.sub_zero,Nat.sub_self];omega
  have budget : debt D U 0 ≤ d := by
    let low := D.filter (fun z => z%2=0)
    let reflected := (U.filter (fun z => z%2=1)).image (fun z => p-z)
    have num : reflected.card = countParity U 1 := by
      apply Finset.card_image_of_injOn
      intro i im j jm e
      have := (reflect (us (Finset.mem_filter.mp im).1)).2.2.1
      have := (reflect (us (Finset.mem_filter.mp jm).1)).2.2.1
      change p-i=p-j at e
      omega
    have setR {u} (m : u∈reflected) : u∈W ∧ u∈M ∧ u%2=0 := by
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨um,odd⟩ := Finset.mem_filter.mp im
      obtain ⟨wm,_,deletion⟩ := Finset.mem_filter.mp um
      have h := reflect wm
      exact ⟨h.1,deletion,by omega⟩
    have sep : Disjoint low reflected := Finset.disjoint_left.mpr
      (fun _ lm rm => Finset.disjoint_left.mp bw (ds (Finset.mem_filter.mp lm).1) (setR rm).1)
    have incl : low ∪ reflected ⊆ M.filter fun u => u%2=0 := by
      intro u um
      rcases Finset.mem_union.mp um with lowMem|rm
      · obtain ⟨m,e⟩ := Finset.mem_filter.mp lowMem
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp m).1,e⟩
      · exact Finset.mem_filter.mpr (setR rm).2
    have capM := Finset.card_le_card incl
    rw [Finset.card_union_of_disjoint sep,num] at capM
    exact capM.trans size
  have rr : Paired R := absorb_upper B d floor finish posB U D ds
    (fun i m => protectedLow i (Finset.mem_inter.mp m).1)
    (by intro i im j jm;have := (Finset.mem_Icc.mp (us im)).1;have := (Finset.mem_Icc.mp jm).2;omega)
    (fun i m => ap.trans (al.trans (Finset.mem_Icc.mp (us m)).1))
    (fun i m => supply i (us m)) debtEq budget
  change Paired (V \ M)
  rw [data]
  apply restore_pairs pr po cap R rr (fun _ m => (Finset.mem_Icc.mp (lim (Finset.mem_union_left _ m))).2)
    T dj (fun _ m => ⟨(Finset.mem_Icc.mp (ts m)).2,(reflect (ts m)).2.2.1⟩) (fun _ m => close m)

#print axioms extend_absorber
end RocheRestart.PairRepair
