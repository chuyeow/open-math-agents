import Progress

namespace RocheRestart.EndpointMatching
open OMA.S_oeis_a088643 (next build row)

/-- The sequence of individual decisions made after an initial history. -/
def Follows (n : ℕ) (r : List ℕ) : List ℕ → Prop
  | [] => True
  | z::zs => next n r = some z ∧ Follows n (r++[z]) zs

lemma build_follows (n f : ℕ) (r : List ℕ) :
    ∃ zs, build n f r = r++zs ∧ Follows n r zs := by
  induction f generalizing r with
  | zero => exact ⟨[],by simp [build],trivial⟩
  | succ f ih =>
    cases h : next n r with
    | none => exact ⟨[],by simp [build,h],trivial⟩
    | some z =>
      obtain ⟨zs,eq,rest⟩ := ih (r++[z])
      exact ⟨z::zs,by simp [build,h,eq,List.append_assoc],h,rest⟩

lemma follows_at {n z : ℕ} (r a b : List ℕ) (h : Follows n r (a++z::b)) :
    next n (r++a) = some z := by
  induction a generalizing r with
  | nil => simpa using h.1
  | cons v vs ih => simpa [List.append_assoc] using ih (r++[v]) h.2

lemma row_edge {n z : ℕ} (pre tail : List ℕ) (ne : pre ≠ [])
    (eq : row n = pre ++ z::tail) : next n pre = some z := by
  obtain ⟨zs,all,walk⟩ := build_follows n n [n]
  change row n = n::zs at all
  obtain ⟨x,pre,rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [all] at eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact follows_at [n] pre tail walk

lemma endpoint_fresh {n t z : ℕ} (pre tail : List ℕ)
    (eq : row n = pre ++ z::tail) (endpoint : (row n).getLast! = t) : t ∉ pre := by
  have last : t ∈ z::tail := by
    rw [eq] at endpoint
    have h : (pre++z::tail).getLast! = (z::tail).getLast! := by
      simp only [List.getLast!_eq_getLast?_getD,List.getLast?_append_of_ne_nil pre (by simp : z::tail ≠ [])]
    rw [h] at endpoint
    rw [←endpoint]
    exact mem_last_of_ne_nil (by simp)
  have distinct := row_nodup n
  rw [eq,List.nodup_append] at distinct
  exact fun old => distinct.2.2 t old t last rfl

/-- Successor in the actual row, with zero as a default outside its edges. -/
def successor (n v : ℕ) := (row n).nextOr v 0

lemma successor_injective {n v w : ℕ} (hv : v ∈ (row n).dropLast)
    (hw : w ∈ (row n).dropLast) (h : successor n v = successor n w) : v = w := by
  unfold successor at h
  rw [List.nextOr_eq_getElem_idxOf_succ_of_mem_dropLast hv,
    List.nextOr_eq_getElem_idxOf_succ_of_mem_dropLast hw] at h
  have eq := (row_nodup n).getElem_inj_iff.mp h
  have index : (row n).idxOf v = (row n).idxOf w := by omega
  have vm := List.idxOf_lt_length_iff.mpr (List.mem_of_mem_dropLast hv)
  have wm := List.idxOf_lt_length_iff.mpr (List.mem_of_mem_dropLast hw)
  exact (List.getElem_idxOf vm).symm.trans ((by simp [index] : (row n)[(row n).idxOf v] = (row n)[(row n).idxOf w]).trans (List.getElem_idxOf wm))

/-- Every processed vertex gets a distinct successor. That successor outranks
each omitted neighbor and is at least the endpoint when the endpoint was a neighbor. -/
theorem successor_constraints {n t v : ℕ} (ht : 1 ≤ t) (tn : t < n)
    (endpoint : (row n).getLast! = t) (hv : v ∈ (row n).dropLast) :
    let z := successor n v
    1 ≤ z ∧ z < n ∧ (v+z).Prime ∧ z ∈ row n ∧
      ((v+t).Prime → t ≤ z) ∧
      ∀ y, 1 ≤ y → y < n → y ∉ row n → (v+y).Prime → y < z := by
  let z := successor n v
  obtain ⟨a,b,h⟩ := List.nextOr_infix_of_mem_dropLast hv 0
  have eq : row n = (a++[v]) ++ z::b := by simpa [z,successor,List.append_assoc] using h.symm
  have move := row_edge (a++[v]) b (by simp) eq
  obtain ⟨zn,zp,_,edge⟩ := legal_next move
  have last : (a++[v]).getLast! = v := by simp
  have seen : z ∈ row n := by simp [eq]
  have rank {u : ℕ} (up : 1 ≤ u) (un : u < n) (free : u ∉ a++[v]) (pr : (v+u).Prime) : u ≤ z := by
    obtain ⟨w,decision,le⟩ := next_ge_candidate (n:=n) up un free (by simpa [last,Nat.add_comm] using pr)
    exact Option.some.inj (decision.symm.trans move) ▸ le
  refine ⟨zp,zn,by simpa [last,Nat.add_comm] using edge,seen,
    rank ht tn (endpoint_fresh _ _ eq endpoint),?_⟩
  intro y yp yn missing pr
  have free : y ∉ a++[v] := fun m => missing (eq ▸ List.mem_append_left _ m)
  have le := rank yp yn free pr
  exact lt_of_le_of_ne le (fun h => missing (h ▸ seen))

lemma terminal_neighbor {n t v : ℕ} (ht : (row n).getLast! = t)
    (hp : 1 ≤ v) (hn : v ≤ n) (ne : v ≠ t) (edge : (v+t).Prime) :
    v ∈ (row n).dropLast := by
  have present : v ∈ row n := by
    by_cases h : v=n
    · subst v
      exact mem_build (n:=n) (f:=n) (r:=[n]) (by simp)
    by_contra absent
    obtain ⟨w,mv,_⟩ := next_ge_candidate (n:=n) hp (by omega) absent (ht ▸ edge)
    rw [row_stopped] at mv
    contradiction
  have rn : row n ≠ [] := List.ne_nil_of_mem present
  have last : (row n).getLast rn = t := by simpa [List.getLast?_eq_some_getLast rn] using ht
  have eq := List.dropLast_concat_getLast rn
  rw [last] at eq
  have mem := eq.symm ▸ present
  exact (List.mem_append.mp (show v ∈ (row n).dropLast++[t] from mem)).resolve_right (by simpa using ne)

end RocheRestart.EndpointMatching

namespace RocheRestart.EndpointMatching
open OMA.S_oeis_a088643 (row)

lemma successor_fresh {n v : ℕ} {seen : List ℕ} (pre : seen <+: row n)
    (newV : v ∉ seen) (hv : v ∈ (row n).dropLast) : successor n v ∉ seen := by
  let z := successor n v
  obtain ⟨a,b,h⟩ := List.nextOr_infix_of_mem_dropLast hv 0
  have eq : row n = (a++[v]) ++ z::b := by simpa [z,successor,List.append_assoc] using h.symm
  have hist : a++[v] <+: row n := eq ▸ List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix pre hist with h₁|h₂
  · have move := row_edge (a++[v]) b (by simp) eq
    exact fun bad => (legal_next move).2.2.1 (h₁.subset bad)
  · exact (newV (h₂.subset (by simp))).elim

/-- Possible successors for a set of as-yet unprocessed vertices. The endpoint
and each proposed omission restrict which edges can pay for each vertex. -/
def slots (n t : ℕ) (seen : List ℕ) (miss demand : Finset ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun z => z ∉ seen ∧ z ∉ miss ∧
    ∃ v ∈ demand, (v+z).Prime ∧ ((v+t).Prime → t ≤ z) ∧
      ∀ y ∈ miss, (v+y).Prime → y < z

theorem necessary_matching {n t : ℕ} (ht : 1 ≤ t) (tn : t < n)
    (ending : (row n).getLast! = t) (seen : List ℕ) (pre : seen <+: row n)
    (miss demand : Finset ℕ)
    (missing : ∀ y ∈ miss, 1 ≤ y ∧ y < n ∧ y ∉ row n)
    (needed : ∀ v ∈ demand, v ∉ seen ∧ v ∈ (row n).dropLast) :
    demand.card ≤ (slots n t seen miss demand).card := by
  apply Finset.card_le_card_of_injOn (successor n)
  · intro v hd
    obtain ⟨fresh,visited⟩ := needed v hd
    obtain ⟨pos,upper,edge,present,rank,skip⟩ := successor_constraints ht tn ending visited
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨pos,upper⟩,successor_fresh pre fresh visited,
      fun m => (missing _ m).2.2 present,v,hd,edge,rank,?_⟩
    intro y m
    obtain ⟨lo,hi,free⟩ := missing y m
    exact skip y lo hi free
  · intro v hv w hw eq
    exact successor_injective (needed _ hv).2 (needed _ hw).2 eq

/-- This version can be used before the row has been computed. Every neighbor
of the proposed endpoint must eventually be processed. -/
theorem endpoint_hall {n t : ℕ} (ht : 1 ≤ t) (tn : t < n)
    (ending : (row n).getLast! = t) (seen : List ℕ) (pre : seen <+: row n)
    (miss demand : Finset ℕ)
    (missing : ∀ y ∈ miss, 1 ≤ y ∧ y < n ∧ y ∉ row n)
    (neighbors : ∀ v ∈ demand, v ∉ seen ∧ 1 ≤ v ∧ v ≤ n ∧ v ≠ t ∧ (v+t).Prime) :
    demand.card ≤ (slots n t seen miss demand).card := by
  apply necessary_matching ht tn ending seen pre miss demand missing
  intro v hv
  obtain ⟨newV,pos,hi,ne,e⟩ := neighbors _ hv
  exact ⟨newV,terminal_neighbor ending pos hi ne e⟩

#print axioms endpoint_hall
end RocheRestart.EndpointMatching

namespace RocheRestart.EndpointMatching
open OMA.S_oeis_a088643 (row)

/-- At any scale, an endpoint with two fresh prime neighbors which also see an
omission needs two different larger successors. -/
theorem two_neighbors {n t y a b : ℕ} (ht : 1 ≤ t) (tn : t < n)
    (ending : (row n).getLast! = t) (seen : List ℕ) (pre : seen <+: row n)
    (hy : 1 ≤ y) (yn : y < n) (missing : y ∉ row n) (ab : a ≠ b)
    (both : ∀ v ∈ ({a,b} : Finset ℕ), v ∉ seen ∧ 1 ≤ v ∧ v ≤ n ∧ v ≠ t ∧ (v+t).Prime ∧ (v+y).Prime) :
    ∃ u w, u ≠ w ∧ u ∉ seen ∧ w ∉ seen ∧
      y < u ∧ y < w ∧ u < n ∧ w < n ∧ (a+u).Prime ∧ (b+w).Prime := by
  have one (v) (m : v ∈ ({a,b} : Finset ℕ)) :=
    both v m
  obtain ⟨af,ap,an,at',atp,ay⟩ := one a (by simp)
  obtain ⟨bf,bp,bn,bt',btp,by'⟩ := one b (by simp)
  have av := terminal_neighbor ending ap an at' atp
  have bv := terminal_neighbor ending bp bn bt' btp
  obtain ⟨_,ua,pa,_,_,sa⟩ := successor_constraints ht tn ending av
  obtain ⟨_,ub,pb,_,_,sb⟩ := successor_constraints ht tn ending bv
  exact ⟨_,_,fun h => ab (successor_injective av bv h),successor_fresh pre af av,
    successor_fresh pre bf bv,sa y hy yn missing ay,sb y hy yn missing by',ua,ub,pa,pb⟩

/-- This obstruction applies to any start, including large starts that enter the
same configuration later. At a proposed stop at 3, both 2 and 8 must have
been processed. If 5 were missing, both would need 9 as their successor. -/
theorem five_visited_of_end_three {n : ℕ} (hn : 9 ≤ n) (seen : List ℕ) (pre : seen <+: row n)
    (low2 : 2 ∉ seen) (low8 : 8 ∉ seen) (used : ∀ u, 10 ≤ u → u < n → u ∈ seen)
    (ending : (row n).getLast! = 3) : 5 ∈ row n := by
  by_contra missing
  obtain ⟨u,w,ne,uf,wf,yu,yw,un,wn,pu,pw⟩ :=
    two_neighbors (a:=2) (b:=8) (by decide) (by omega) ending seen pre
      (y:=5) (by decide) (by omega) missing (by decide) (by
        intro v hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact ⟨low2,by decide,by omega,by decide,by decide,by decide⟩
        · exact ⟨low8,by decide,by omega,by decide,by decide,by decide⟩)
  have uh : u < 10 := by by_contra! h; exact uf (used u h un)
  have wh : w < 10 := by by_contra! h; exact wf (used w h wn)
  interval_cases u <;> interval_cases w <;> norm_num at *

#print axioms five_visited_of_end_three
end RocheRestart.EndpointMatching
