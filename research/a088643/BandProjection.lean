import LeastPartner
import PairRepair

namespace RocheRestart.BandProjection
open RocheRestart.Vacancies (Edge order scan consume)
open RocheRestart.VacancyPath (earlier Joins)

private theorem commute_pair (es : List Edge) (s : Finset ℕ) {x y : ℕ}
    (no : ∀ e∈es, e.1≠x ∧ e.1≠y ∧ e.2≠x ∧ e.2≠y) :
    scan es (insert x (insert y s))=insert x (insert y (scan es s)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ax,ay,bx,by'⟩ := no e (by simp)
    have step : consume e (insert x (insert y s))=insert x (insert y (consume e s)) := by
      simp only [consume,Finset.mem_insert,ax,ay,bx,by',false_or]
      split
      · simp [Finset.erase_insert_of_ne,ax.symm,ay.symm,bx.symm,by'.symm]
      · rfl
    change scan es (consume e (insert x (insert y s)))=insert x (insert y (scan es (consume e s)))
    rw [step];exact ih _ (fun f m => no f (by simp [m]))

/-- A complete top-sum pair can be removed before the canonical scan.
The entire set of final unmatched vertices is preserved. -/
theorem drop_pair {n p x y : ℕ} (yp : 1≤y) (xy : y<x) (xn : x≤n) (sum : x+y=p)
    (prime : p.Prime) (cap : ∀ q, q.Prime → q<2*n → q≤p)
    (s : Finset ℕ) (xf : x∉s) (yf : y∉s) :
    scan (order n) (insert x (insert y s))=scan (order n) s := by
  have em := Vacancies.mem_order yp xy n xn (sum ▸ prime)
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp em
  have sort := VacancyPath.order_sorted n
  rw [eq,List.pairwise_append] at sort
  have none (f : Edge) (fm : f∈pre) : f.1≠x ∧ f.1≠y ∧ f.2≠x ∧ f.2≠y := by
    have ord := sort.2.2 f fm (x,y) (by simp)
    have inOrder : f∈order n := eq ▸ List.mem_append_left _ fm
    obtain ⟨sz,ub⟩ := Vacancies.order_ends n f inOrder
    have pr := (LeastPartner.order_prime inOrder).2
    have le := cap _ pr (by omega)
    change x<f.1 ∨ x=f.1 ∧ y<f.2 at ord
    omega
  have comm := commute_pair pre s none
  let R := scan pre s
  have small := Vacancies.scan_subset pre s
  have xr : x∉R := fun m => xf (small m)
  have yr : y∉R := fun m => yf (small m)
  have matched : consume (x,y) (insert x (insert y R))=R := by
    simp [consume,show x≠y by omega,xr,yr]
  have idle : consume (x,y) R=R := by simp [consume,xr]
  rw [eq]
  simp only [scan,List.foldl_append,List.foldl_cons]
  change scan post (consume (x,y) (scan pre (insert x (insert y s))))=scan post (consume (x,y) R)
  rw [comm,matched,idle]

/-- When an upper band is closed under reflection about its top prime, all
its vertices can be ignored while computing any vacancies in the rest. -/
theorem strip {n p : ℕ} (prime : p.Prime) (odd : p%2=1)
    (cap : ∀ q, q.Prime → q<2*n → q≤p) (s t : Finset ℕ) (dis : Disjoint s t)
    (upper : ∀ i∈t, i≤n ∧ i<p)
    (closed : ∀ i∈t, p-i∈t) : scan (order n) (s∪t)=scan (order n) s := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|nonempty
    · simp
    let x := t.max' nonempty
    let y := p-x
    have xm : x∈t := t.max'_mem nonempty
    have ym : y∈t := closed _ xm
    have a := upper _ xm
    have b := upper _ ym
    have xy : y<x := by have h := t.le_max' y ym;change y≤x at h;dsimp [y] at *;omega
    have sum : x+y=p := by dsimp [y];omega
    let small := (t.erase x).erase y
    have incl : small⊆t := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have lt : small⊂t := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset xm)
    have clo (i) (m : i∈small) : p-i∈small := by
      obtain ⟨dy,dx,old⟩ := (Finset.mem_erase.mp m).imp_right Finset.mem_erase.mp
      have := upper i old
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,closed i old⟩⟩
    have eq : s∪t=insert x (insert y (s∪small)) := by
      ext w;simp only [small,Finset.mem_erase,Finset.mem_insert,Finset.mem_union];grind
    rw [eq,drop_pair (by dsimp [y];omega) xy a.1 sum prime cap]
    · exact ih small lt (dis.mono_right incl) (fun i m => upper i (incl m)) clo
    · simp [small,show x∉s from fun m => Finset.disjoint_left.mp dis m xm]
    · simp [small,show y∉s from fun m => Finset.disjoint_left.mp dis m ym]

/-- At every actual prefix whose tip is below the initial reflected band,
the unused part of that band is closed under reflection. Arbitrary changes
below the band have no effect on this projection. -/
theorem project_at_low_tip {n f : ℕ} (big : 2≤n)
    (low : (OMA.S_oeis_a088643.build n f [n]).getLast! < topPrime n-n)
    (S : Finset ℕ) (agrees : ∀ w, topPrime n-n≤w →
      (w∈S ↔ w∈left n (OMA.S_oeis_a088643.build n f [n]))) :
    scan (order n) S=scan (order n) (S.filter (fun w => w<topPrime n-n)) := by
  let r := OMA.S_oeis_a088643.build n f [n]
  let p := topPrime n
  let L := p-n
  let lower := S.filter fun w => w<L
  let band := S.filter fun w => L≤w
  obtain ⟨np,pn,pr,cap⟩ := topPrime_spec n big
  change n<p at np
  change p<2*n at pn
  have odd := pr.eq_two_or_odd
  have po : p%2=1 := by dsimp [p] at *;omega
  have dis : Disjoint lower band := by
    apply Finset.disjoint_left.mpr
    intro w a b;exact (not_le_of_gt (Finset.mem_filter.mp a).2) (Finset.mem_filter.mp b).2
  have bounds (i) (m : i∈band) : 1 ≤ i ∧ i≤n ∧ i∉r := by
    obtain ⟨sm,hi⟩ := Finset.mem_filter.mp m
    exact mem_left.mp ((agrees i hi).mp sm)
  have closed (i) (m : i∈band) : p-i∈band := by
    obtain ⟨ip,hi,newI⟩ := bounds i m
    have bi : L ≤ i := (Finset.mem_filter.mp m).2
    have jlo : L≤p-i := by dsimp [L];omega
    have jn : p-i≤n := by dsimp [L] at bi;omega
    have jp : 1≤p-i := by omega
    have fresh : p-i∉r := by
      intro old
      have init : p-i∈[n] → i∉[n] → [n].getLast!=p-i := by simp;omega
      have tip := pending_mate (x:=p-i) (y:=i) jn ip hi pr (by omega) cap f [n] (by simp) init old newI
      change r.getLast!=p-i at tip
      change r.getLast!<L at low
      omega
    exact Finset.mem_filter.mpr ⟨(agrees _ jlo).mpr (mem_left.mpr ⟨jp,jn,fresh⟩),jlo⟩
  have decomp : S=lower∪band := by
    ext w
    by_cases h : w<L
    · simp [lower,band,h,not_le.mpr h]
    · simp [lower,band,h,le_of_not_gt h]
  have result := strip (n:=n) pr po cap lower band dis
    (fun i m => ⟨(bounds i m).2.1,by have := (bounds i m).2.1;omega⟩) closed
  change scan (order n) S=scan (order n) lower
  rwa [←decomp] at result

theorem opening_at_low_tip {n f : ℕ} (big : 2≤n)
    (low : (OMA.S_oeis_a088643.build n f [n]).getLast! < topPrime n-n) :
    let r := OMA.S_oeis_a088643.build n f [n]
    scan (order n) (StablePairs.opening n r)=scan (order n)
      ((StablePairs.opening n r).filter (fun w => w<topPrime n-n)) := by
  let r := OMA.S_oeis_a088643.build n f [n]
  have root : n∈r := mem_build (by simp)
  have tip := mem_last_of_ne_nil (List.ne_nil_of_mem root)
  have rp := (build_bounds (n:=n) (r:=[n]) (f:=f) (by simp;omega) _ tip).1
  change r.getLast! < topPrime n-n at low
  apply project_at_low_tip big low
  intro w large
  have ne : w≠r.getLast! := by omega
  have one : w≠1 := by omega
  change w∈StablePairs.opening n r ↔ w∈left n r
  unfold StablePairs.opening FirstCut.active
  split <;> simp only [Finset.mem_insert,Finset.mem_erase] <;> tauto

/-- At *every* prefix, all unpaired upper vertices in the unused set reduce
to at most the one reflected partner of the current tip. Thus the canonical
scan of all unused numbers has exactly the same vacancies as a scan on the
lower part plus that possible singleton. -/
theorem unused_projection {n f : ℕ} (big : 2≤n) :
    let r := OMA.S_oeis_a088643.build n f [n]
    let p := topPrime n
    scan (order n) (left n r) = scan (order n)
      ((left n r).filter (fun w => w<p-n ∨ w=p-r.getLast!)) := by
  let r := OMA.S_oeis_a088643.build n f [n]
  let S := left n r
  let p := topPrime n
  let L := p-n
  let R := S.filter (fun w => w<L ∨ w=p-r.getLast!)
  let T := S.filter (fun w => L≤w ∧ w≠p-r.getLast!)
  obtain ⟨np,_,pr,cap⟩ := topPrime_spec n big
  change n<p at np
  have po : p%2=1 := by have := pr.eq_two_or_odd;dsimp [p] at *;omega
  have root : n∈r := mem_build (by simp)
  have last := mem_last_of_ne_nil (List.ne_nil_of_mem root)
  have tip := (build_bounds (n:=n) (r:=[n]) (f:=f) (by simp;omega) _ last).2
  change r.getLast!≤n at tip
  have dis : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro w rm tm
    have h := (Finset.mem_filter.mp rm).2
    have t := (Finset.mem_filter.mp tm).2
    omega
  have closed (i) (m : i∈T) : p-i∈T := by
    obtain ⟨sm,hi,ne⟩ := Finset.mem_filter.mp m
    obtain ⟨ip,ib,free⟩ := mem_left.mp sm
    have jlo : L≤p-i := by dsimp [L];omega
    have jb : p-i≤n := by dsimp [L] at hi;omega
    have jm : p-i∉r := by
      intro old
      have init : p-i∈[n] → i∉[n] → [n].getLast!=p-i := by simp;omega
      have hit := pending_mate (x:=p-i) (y:=i) jb ip ib pr (by omega) cap f [n] (by simp) init old free
      change r.getLast!=p-i at hit
      omega
    have diff : i≠r.getLast! := fun eq => free (eq ▸ last)
    exact Finset.mem_filter.mpr ⟨mem_left.mpr ⟨by omega,jb,jm⟩,jlo,by omega⟩
  have decomp : S=R∪T := by
    ext w;simp only [R,T,Finset.mem_union,Finset.mem_filter]
    have cases : w<L ∨ L≤w := by omega
    tauto
  have compact := strip (n:=n) pr po cap R T dis (by
    intro i m
    have ub := (mem_left.mp (Finset.mem_filter.mp m).1).2.1
    exact ⟨ub,by omega⟩) closed
  change scan (order n) S=scan (order n) R
  rwa [←decomp] at compact

#print axioms strip
#print axioms opening_at_low_tip
#print axioms unused_projection
end RocheRestart.BandProjection
