import EndpointMatching

namespace RocheRestart.FirstCut
open OMA.S_oeis_a088643 (row next build)

/-- A coloring respects the edges when prime-sum neighbors have the same color. -/
def Respects (s : Finset ℕ) (c : ℕ → Bool) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, (u+v).Prime → c u = c v

/-- A finite undirected graph is connected exactly when every coloring that
respects its edges is constant on its vertices. This includes the empty set. -/
def Connected (s : Finset ℕ) : Prop := ∀ c, Respects s c → ∀ u ∈ s, ∀ v ∈ s, c u = c v

/-- The entire lower interval is connected for every size, by Bertrand's postulate. -/
theorem interval_connected (n : ℕ) : Connected (Finset.Icc 1 n) := by
  intro c edges u hu v hv
  have allSame (x : ℕ) (hx : x ∈ Finset.Icc 1 n) : c x = c 1 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      obtain ⟨xp,xn⟩ := Finset.mem_Icc.mp hx
      by_cases one : x=1
      · simp [one]
      obtain ⟨p,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
      have odd := pr.eq_two_or_odd
      have yn : p-x < x := by omega
      have mem := Finset.mem_Icc.mpr (show 1 ≤ p-x ∧ p-x ≤ n by omega)
      exact (edges _ hx _ mem (by simpa [show x+(p-x)=p by omega] using pr)).trans (ih _ yn mem)
  exact (allSame u hu).trans (allSame v hv).symm

/-- Removing x preserves connectivity if the neighbors left behind remain
connected to its chosen neighbor z in the remaining graph. -/
lemma remove_tip {s : Finset ℕ} {x z : ℕ} (fresh : x ∉ s)
    (before : Connected (insert x s))
    (localRule : ∀ c, Respects s c → ∀ y ∈ s, (x+y).Prime → c y = c z) :
    Connected s := by
  intro c edges u hu v hv
  let extend := fun a => if a=x then c z else c a
  have agrees (a : ℕ) (ha : a ∈ s) : extend a = c a := by
    have ne : a ≠ x := fun e => fresh (e ▸ ha)
    simp [extend,ne]
  have extended : Respects (insert x s) extend := by
    intro a ha b hb edge
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with eq|hb
    · simp [eq]
    · rw [agrees b hb];simpa [extend] using (localRule c edges b hb edge).symm
    · subst b
      rw [agrees a ha];simpa [extend] using localRule c edges a ha (by rwa [Nat.add_comm])
    · rw [agrees a ha,agrees b hb];exact edges a ha b hb edge
  simpa only [agrees u hu,agrees v hv] using before extend extended u (Finset.mem_insert_of_mem hu)
    v (Finset.mem_insert_of_mem hv)

def active (n : ℕ) (r : List ℕ) := insert r.getLast! (left n r)

lemma starting (n : ℕ) (hn : 1≤n) : active n [n] = Finset.Icc 1 n := by
  ext z
  simp only [active,Finset.mem_insert,mem_left,List.mem_singleton,Finset.mem_Icc]
  change (z=n ∨ 1≤z ∧ z≤n ∧ z≠n) ↔ _
  omega

lemma after {n z : ℕ} (r : List ℕ) (move : next n r=some z) :
    active n (r++[z]) = left n r := by
  obtain ⟨zn,zp,free,_⟩ := legal_next move
  have m := (mem_left (r:=r) (n:=n)).mpr ⟨zp,zn.le,free⟩
  simpa [active,left_step] using Finset.insert_erase m

/-- At an actual choice, a cut separates the largest eligible neighbor from
another still-unused neighbor of the same current term. -/
def Cut (n : ℕ) (r : List ℕ) : Prop := ∃ z, next n r = some z ∧
  ∃ c, Respects (left n r) c ∧ ∃ y ∈ left n r, (r.getLast!+y).Prime ∧ c y ≠ c z

lemma next_time (n f : ℕ) (r : List ℕ) : build n (f+1) r =
    match next n (build n f r) with
    | none => build n f r
    | some z => build n f r ++ [z] := by
  rw [build_add]
  cases h : next n (build n f r) <;> simp [build,h]

theorem connected_until_cut (n : ℕ) (hn : 1 ≤ n) (f : ℕ)
    (safe : ∀ j < f, ¬ Cut n (build n j [n])) :
    Connected (active n (build n f [n])) := by
  induction f with
  | zero => simpa [build,starting n hn] using interval_connected n
  | succ f ih =>
    have before := ih (fun j hj => safe j (by omega))
    rw [next_time]
    let r := build n f [n]
    change Connected (active n (match next n r with | none => r | some z => r++[z]))
    cases step : next n r with
    | none => exact before
    | some z =>
      simp only
      rw [after r step]
      have seen : n ∈ r := mem_build (by simp)
      have last := mem_last_of_ne_nil (List.ne_nil_of_mem seen)
      obtain ⟨zn,zp,free,edge⟩ := legal_next step
      apply remove_tip (x:=r.getLast!) (z:=z) (fun m => (mem_left.mp m).2.2 last)
        before
      intro c edges y hy pr
      by_contra ne
      exact safe f (by omega) ⟨z,step,c,edges,y,hy,pr,ne⟩

theorem full_of_no_cut {n : ℕ} (hn : 1 ≤ n)
    (safe : ∀ f<n, ¬ Cut n (build n f [n])) : (row n).toFinset = Finset.Icc 1 n := by
  have conn := connected_until_cut n hn n safe
  change Connected (active n (row n)) at conn
  let t := (row n).getLast!
  let c := fun u => decide (u=t)
  have seen : n ∈ row n := mem_build (r:=[n]) (by simp)
  have last : t ∈ row n := mem_last_of_ne_nil (List.ne_nil_of_mem seen)
  have noEdge {y} (free : y ∈ left n (row n)) : ¬(t+y).Prime := by
    intro pr
    obtain ⟨z,step,_⟩ := choose_left seen free (by simpa only [t,Nat.add_comm] using pr)
    rw [row_stopped] at step
    contradiction
  have edges : Respects (active n (row n)) c := by
    intro a ha b hb prime
    rcases Finset.mem_insert.mp ha with h|ha <;> rcases Finset.mem_insert.mp hb with h'|hb
    · simp [h,h']
    · exact (noEdge hb (by simpa only [h,t] using prime)).elim
    · exact (noEdge ha (by simpa only [h',Nat.add_comm,t] using prime)).elim
    · have a' : a ≠ t := fun e => (mem_left.mp ha).2.2 (e ▸ last)
      have b' : b ≠ t := fun e => (mem_left.mp hb).2.2 (e ▸ last)
      simp [c,a',b']
  ext y
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp [hn]) y
  · intro ⟨yp,yn⟩
    by_contra miss
    have hole := (mem_left (r:=row n)).mpr ⟨yp,yn,miss⟩
    have col := conn c edges t (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hole)
    have diff : y ≠ t := fun e => miss (e ▸ last)
    simp [c,diff] at col

#print axioms full_of_no_cut
end RocheRestart.FirstCut

namespace RocheRestart.FirstCut
open OMA.S_oeis_a088643 (row build next)
open EndpointMatching (Follows build_follows)

private lemma uniform_trace {n : ℕ} {s : Finset ℕ} {c : ℕ → Bool} (edges : Respects s c)
    (r rest : List ℕ) (tip : r.getLast! ∈ s) (trace : Follows n r rest)
    (within : ∀ x ∈ rest, x ∈ s) : ∀ x ∈ rest, c x = c r.getLast! := by
  induction rest generalizing r with
  | nil => simp
  | cons z zs ih =>
    have zmem : z ∈ s := within z (by simp)
    have edge := (legal_next trace.1).2.2.2
    have color := edges _ zmem _ tip edge
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact color
    · have same := ih (r++[z]) (by simpa only [List.getLast!_eq_getLast?_getD,
        List.getLast?_concat,Option.getD_some] using zmem) trace.2
        (fun y hy => within y (List.mem_cons_of_mem _ hy)) x tail
      simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_concat,Option.getD_some] using same.trans (by simpa using color)

theorem no_cut_of_full {n : ℕ} (full : (row n).toFinset = Finset.Icc 1 n) (f : ℕ) :
    ¬ Cut n (build n f [n]) := by
  let r := build n f [n]
  rintro ⟨z,move,c,edges,y,avail,_,diff⟩
  change next n r = some z at move
  change Respects (left n r) c at edges
  change y ∈ left n r at avail
  obtain ⟨tail,path,trace⟩ := build_follows n n (r++[z])
  have before : build n (f+1) [n] = r++[z] := by rw [next_time];change (match next n r with | none => r | some v => r++[v])=_;rw [move]
  have done : build n n (build n (f+1) [n])=row n := by
    rw [←build_add,Nat.add_comm (f+1) n,build_add]
    exact build_of_stuck (row_stopped n) _
  have eq : row n = r++z::tail := by
    rw [←done,before,path,List.append_assoc];rfl
  have distinct := row_nodup n
  rw [eq,List.nodup_append] at distinct
  have within (w : ℕ) (hw : w ∈ z::tail) : w ∈ left n r := by
    have bounds : w ∈ (row n).toFinset := by rw [eq];exact List.mem_toFinset.mpr (List.mem_append_right _ hw)
    rw [full] at bounds
    exact mem_left.mpr ⟨(Finset.mem_Icc.mp bounds).1,(Finset.mem_Icc.mp bounds).2,fun seen => distinct.2.2 w seen w hw rfl⟩
  obtain ⟨yp,yn,yfree⟩ := mem_left.mp avail
  have present : y ∈ row n := by rw [←List.mem_toFinset,full];exact Finset.mem_Icc.mpr ⟨yp,yn⟩
  rw [eq] at present
  rcases List.mem_cons.mp ((List.mem_append.mp present).resolve_left yfree) with e|yt
  · exact diff (e ▸ rfl)
  · apply diff
    have same := uniform_trace edges (r++[z]) tail (by simpa using within z (by simp))
      trace (fun w hw => within w (List.mem_cons_of_mem _ hw)) y yt
    simpa using same

theorem original_iff_no_cut :
    (type_of% @OMA.S_oeis_a088643.main) ↔ ∀ n : ℕ, 1 ≤ n → ∀ f<n, ¬ Cut n (build n f [n]) := by
  constructor
  · exact fun full n hn f _ => no_cut_of_full (full n hn) f
  · exact fun safe n hn => full_of_no_cut hn (safe n hn)

/-- When a fresh interval separates two branches at a greedy choice, at least
one eligible neighbor has no prime sum with any vertex in that interval. -/
theorem cut_needs_prime_gap {n k : ℕ} {r : List ℕ} (hk : 1 ≤ k)
    (core : Finset.Icc 1 k ⊆ left n r) (cut : Cut n r) :
    ∃ w ∈ left n r, k<w ∧ (r.getLast!+w).Prime ∧
      ∀ p, w<p → p≤w+k → ¬p.Prime := by
  obtain ⟨z,mv,c,edges,y,ym,ye,apart⟩ := cut
  obtain ⟨zn,zp,free,ze⟩ := legal_next mv
  have zm := (mem_left (r:=r) (n:=n)).mpr ⟨zp,zn.le,free⟩
  have one : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl,hk⟩
  have small (a) (ha : a ∈ Finset.Icc 1 k) : c a=c 1 :=
    interval_connected k c (fun u hu v hv e => edges _ (core hu) _ (core hv) e) a ha 1 one
  obtain ⟨w,wm,wp,off⟩ : ∃ w ∈ left n r, (r.getLast!+w).Prime ∧ c w ≠ c 1 := by
    by_cases h : c y=c 1
    · exact ⟨z,zm,by rwa [Nat.add_comm],fun e => apart (h.trans e.symm)⟩
    · exact ⟨y,ym,ye,h⟩
  refine ⟨w,wm,?_,wp,?_⟩
  · by_contra! le
    exact off (small w (Finset.mem_Icc.mpr ⟨(mem_left.mp wm).1,le⟩))
  · intro p lo hi prime
    have pm := Finset.mem_Icc.mpr (show 1 ≤ p-w ∧ p-w ≤ k by omega)
    exact off ((edges w wm _ (core pm) (by rwa [show w+(p-w)=p by omega])).trans (small _ pm))

#print axioms original_iff_no_cut
#print axioms cut_needs_prime_gap
end RocheRestart.FirstCut
