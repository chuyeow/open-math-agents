import StablePairs

namespace RocheRestart.Vacancies
open RocheRestart.StablePairs (Paired)

abbrev Edge := ℕ × ℕ

def consume (edge : Edge) (s : Finset ℕ) :=
  if edge.1 ∈ s ∧ edge.2 ∈ s then (s.erase edge.1).erase edge.2 else s

def scan (edges : List Edge) (s : Finset ℕ) := edges.foldl (fun t e => consume e t) s

def Apart (s t : Finset ℕ) : Prop :=
  (∃ x ∉ s, t=insert x s) ∨ (∃ x ∉ t, s=insert x t)

lemma apart_symm {s t} (a : Apart s t) : Apart t s := a.symm

private lemma one_edge {s : Finset ℕ} {x : ℕ} (fresh : x∉s) (e : Edge) (distinct : e.1≠e.2) :
    Apart (consume e s) (consume e (insert x s)) := by
  rcases e with ⟨a,b⟩
  change a≠b at distinct
  by_cases use : a∈s ∧ b∈s
  · have use' : a ∈ insert x s ∧ b ∈ insert x s :=
      ⟨Finset.mem_insert_of_mem use.1,Finset.mem_insert_of_mem use.2⟩
    have ax : a≠x := fun h => fresh (h ▸ use.1)
    have bx : b≠x := fun h => fresh (h ▸ use.2)
    simp only [consume,if_pos use,if_pos use']
    exact Or.inl ⟨x,by simp [fresh],by simp [Finset.erase_insert_of_ne,Ne.symm ax,Ne.symm bx]⟩
  by_cases use' : a∈insert x s ∧ b∈insert x s
  · simp only [consume,if_neg use,if_pos use']
    rcases Finset.mem_insert.mp use'.1 with ax|am
    · subst a
      have bm := (Finset.mem_insert.mp use'.2).resolve_left distinct.symm
      rw [Finset.erase_insert fresh]
      exact Or.inr ⟨b,Finset.notMem_erase _ _,(Finset.insert_erase bm).symm⟩
    · have bx := (Finset.mem_insert.mp use'.2).resolve_right (fun bm => use ⟨am,bm⟩)
      subst b
      rw [Finset.erase_right_comm,Finset.erase_insert fresh]
      exact Or.inr ⟨a,Finset.notMem_erase _ _,(Finset.insert_erase am).symm⟩
  · simp only [consume,if_neg use,if_neg use']
    exact Or.inl ⟨x,fresh,rfl⟩

lemma scan_apart (edges : List Edge) (different : ∀ e∈edges, e.1≠e.2)
    {s t : Finset ℕ} (near : Apart s t) : Apart (scan edges s) (scan edges t) := by
  induction edges generalizing s t with
  | nil => exact near
  | cons e es ih =>
    apply ih (fun i m => different i (List.mem_cons_of_mem e m))
    rcases near with ⟨x,free,rfl⟩|⟨x,free,rfl⟩
    · exact one_edge free e (different e (by simp))
    · exact apart_symm (one_edge free e (different e (by simp)))

/-- In a fixed greedy matching order, deleting one matched vertex leaves
exactly one unmatched vertex. -/
lemma one_vacancy {edges : List Edge} (distinct : ∀ e∈edges, e.1≠e.2)
    {s : Finset ℕ} (complete : scan edges s=∅) {x : ℕ} (xm : x∈s) :
    ∃ z, scan edges (s.erase x)={z} := by
  have near : Apart (s.erase x) s := Or.inl ⟨x,Finset.notMem_erase _ _,(Finset.insert_erase xm).symm⟩
  have get := scan_apart edges distinct near
  rw [complete] at get
  rcases get with ⟨z,_,bad⟩|⟨z,_,eq⟩
  · have m : z∈(∅ : Finset ℕ) := bad ▸ Finset.mem_insert_self _ _
    simp at m
  · exact ⟨z,by simpa using eq⟩

/-- Start the same scan with two fewer vertices. Either all vertices still
match, or two remain and one of them is the single-deletion vacancy. -/
theorem two_vacancies {edges : List Edge} (distinct : ∀ e∈edges, e.1≠e.2)
    {s : Finset ℕ} (complete : scan edges s=∅) {x y : ℕ} (xm : x∈s) (ym : y∈s) (ne : x≠y) :
    ∃ u, scan edges (s.erase x)={u} ∧
      (scan edges ((s.erase x).erase y)=∅ ∨
        ∃ v≠u, scan edges ((s.erase x).erase y)={v,u}) := by
  obtain ⟨u,first⟩ := one_vacancy distinct complete xm
  have ym' : y∈s.erase x := Finset.mem_erase.mpr ⟨ne.symm,ym⟩
  have near : Apart ((s.erase x).erase y) (s.erase x) :=
    Or.inl ⟨y,Finset.notMem_erase _ _,(Finset.insert_erase ym').symm⟩
  have get := scan_apart edges distinct near
  rw [first] at get
  refine ⟨u,first,?_⟩
  rcases get with ⟨v,free,eq⟩|⟨v,free,eq⟩
  · left
    have e : v=u := Finset.mem_singleton.mp (eq ▸ Finset.mem_insert_self _ _)
    subst v
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w wm
    have old : w∈({u}:Finset ℕ) := eq ▸ Finset.mem_insert_of_mem wm
    exact free (Finset.mem_singleton.mp old ▸ wm)
  · exact Or.inr ⟨v,by simpa using free,eq⟩

/-- Visit vertices from largest to smallest and try their smaller prime-sum
neighbors in descending order. Every edge appears once. -/
def partners (x : ℕ) : ℕ → List Edge
  | 0 => []
  | k+1 => if (x+(k+1)).Prime then (x,k+1)::partners x k else partners x k

def order : ℕ → List Edge
  | 0 => []
  | k+1 => partners (k+1) k ++ order k

lemma partners_from {x k : ℕ} {e : Edge} (m : e∈partners x k) :
    e.1=x ∧ 1≤e.2 ∧ e.2≤k ∧ (x+e.2).Prime := by
  induction k with
  | zero => simp [partners] at m
  | succ k ih =>
    rw [partners] at m
    split at m
    · rcases List.mem_cons.mp m with rfl|h
      · exact ⟨rfl,by omega,le_rfl,by assumption⟩
      · exact (ih h).imp_right (fun a => ⟨a.1,by have := a.2.1;omega,a.2.2⟩)
    · exact (ih m).imp_right (fun a => ⟨a.1,by have := a.2.1;omega,a.2.2⟩)

lemma order_ends (n : ℕ) (e : Edge) (m : e∈order n) :
    e.2<e.1 ∧ e.1≤n := by
  induction n with
  | zero => simp [order] at m
  | succ n ih =>
    rcases List.mem_append.mp m with p|p
    · obtain ⟨eq,_,low,_⟩ := partners_from p
      exact ⟨by omega,by omega⟩
    · obtain ⟨lt,hi⟩ := ih p
      exact ⟨lt,by omega⟩

lemma scan_idle (edges : List Edge) (s : Finset ℕ) (no : ∀ e∈edges, e.1∉s) :
    scan edges s=s := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have skip : consume e s=s := by simp [consume,no e (by simp)]
    change scan es (consume e s)=s
    rw [skip];exact ih (fun j m => no j (List.mem_cons_of_mem e m))

private lemma scan_keeps {w : ℕ} (edges : List Edge) (s : Finset ℕ) (wm : w∈s)
    (none : ∀ e∈edges, w≠e.1 ∧ w≠e.2) : w∈scan edges s := by
  induction edges generalizing s with
  | nil => exact wm
  | cons e es ih =>
    apply ih (s:=consume e s) _ (fun j m => none j (List.mem_cons_of_mem e m))
    obtain ⟨h,h'⟩ := none e (by simp)
    unfold consume;split <;> simp [wm,h,h']

#print axioms two_vacancies

theorem block_action (v k : ℕ) (below : k<v) (s : Finset ℕ) (vm : v∈s) :
    (scan (partners v k) s = s ∧ ∀ w ∈ s, 1≤w → w≤k → ¬(v+w).Prime) ∨
    ∃ u ∈ s, 1≤u ∧ u≤k ∧ (v+u).Prime ∧
      (∀ w∈s, 1≤w → w≤k → (v+w).Prime → w≤u) ∧
      scan (partners v k) s = (s.erase v).erase u := by
  induction k with
  | zero => exact Or.inl ⟨rfl,by omega⟩
  | succ k ih =>
    by_cases pr : (v+(k+1)).Prime
    · by_cases km : k+1∈s
      · right
        refine ⟨k+1,km,by omega,le_rfl,pr,fun _ _ _ h _ => h,?_⟩
        rw [partners,if_pos pr]
        change scan (partners v k) (consume (v,k+1) s)=_
        simp only [consume,if_pos (And.intro vm km)]
        apply scan_idle
        intro e m;rw [(partners_from m).1];simp
      · have skip : scan (partners v (k+1)) s=scan (partners v k) s := by
          rw [partners,if_pos pr]
          change scan (partners v k) (consume (v,k+1) s)=_
          simp [consume,km]
        rw [skip]
        have shrink (w) (wm : w∈s) (bound : w≤k+1) : w≤k := by
          have ne : w≠k+1 := fun e => km (e ▸ wm)
          omega
        rcases ih (by omega) with ⟨eq,no⟩|⟨u,um,up,uk,edge,best,eq⟩
        · exact Or.inl ⟨eq,fun w wm wp wk => no w wm wp (shrink w wm wk)⟩
        · exact Or.inr ⟨u,um,up,by omega,edge,fun w wm wp wk =>
            best w wm wp (shrink w wm wk),eq⟩
    · rw [partners,if_neg pr]
      rcases ih (by omega) with ⟨eq,no⟩|⟨u,um,up,uk,edge,best,eq⟩
      · refine Or.inl ⟨eq,?_⟩
        intro w wm wp wk p
        by_cases e : w=k+1
        · exact pr (e ▸ p)
        · exact no w wm wp (by omega) p
      · refine Or.inr ⟨u,um,up,by omega,edge,?_,eq⟩
        intro w wm wp wk p
        by_cases e : w=k+1
        · exact (pr (e ▸ p)).elim
        · exact best w wm wp (by omega) p

theorem canonical_iff (n : ℕ) (s : Finset ℕ) (bounds : ∀ w∈s, 1≤w ∧ w≤n) :
    Paired s ↔ scan (order n) s=∅ := by
  induction n generalizing s with
  | zero =>
    have empty : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro w m;have := bounds _ m;omega)
    simp [empty,order,scan,Paired.empty]
  | succ n ih =>
    have split : scan (order (n+1)) s = scan (order n) (scan (partners (n+1) n) s) := by
      simp only [order,scan,List.foldl_append]
    rw [split]
    by_cases vm : n+1∈s
    · rcases block_action (n+1) n (by omega) s vm with ⟨eq,no⟩|⟨u,um,up,un,edge,best,eq⟩
      · rw [eq]
        constructor
        · intro paired
          obtain ⟨u,um,ne,pr⟩ := StablePairs.paired_neighbor paired _ vm
          obtain ⟨up,un⟩ := bounds _ um
          exact (no u um up (by omega) (by rwa [Nat.add_comm])).elim
        · intro zero
          have keep := scan_keeps (order n) s vm (by
            intro e m;have := order_ends n e m;omega)
          simp [zero] at keep
      · let R := (s.erase (n+1)).erase u
        have sub {w} (m : w∈R) : w≠n+1 ∧ w∈s := Finset.mem_erase.mp (Finset.mem_erase.mp m).2
        have rb (w) (m : w∈R) : 1≤w ∧ w≤n := by
          obtain ⟨diff,wm⟩ := sub m
          have := bounds _ wm;omega
        rw [eq,←ih R rb]
        constructor
        · intro good
          apply StablePairs.delete_mutual good (n+1) u vm um (by omega) edge
          · intro w wm ne pr
            obtain ⟨wp,wn⟩ := bounds _ wm
            exact best w wm wp (by omega) pr
          · exact fun w wm _ _ => (bounds _ wm).2
        · intro good
          have ue : u∈s.erase (n+1) := Finset.mem_erase.mpr ⟨by omega,um⟩
          have out : insert (n+1) (insert u R)=s := by
            unfold R;rw [Finset.insert_erase ue,Finset.insert_erase vm]
          rw [←out]
          exact Paired.pair (by omega) (Finset.notMem_erase _ _) (fun w wm => by have := rb w wm;omega)
            edge (fun w wm => best w (sub wm).2 (rb w wm).1 (rb w wm).2) good
    · have idle := scan_idle (partners (n+1) n) s (by intro e m;rwa [(partners_from m).1])
      rw [idle]
      apply ih
      intro w wm
      have ne : w≠n+1 := fun e => vm (e ▸ wm)
      have := bounds _ wm;omega

#print axioms canonical_iff

lemma scan_subset (edges : List Edge) (s : Finset ℕ) : scan edges s ⊆ s := by
  induction edges generalizing s with
  | nil => exact fun _ m => m
  | cons e es ih =>
    apply (ih (consume e s)).trans
    unfold consume;split
    · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · exact fun _ m => m

lemma edge_excludes (edges : List Edge) (s : Finset ℕ) {e : Edge} (em : e∈edges) :
    ¬(e.1∈scan edges s ∧ e.2∈scan edges s) := by
  induction edges generalizing s with
  | nil => simp at em
  | cons f fs ih =>
    rcases List.mem_cons.mp em with rfl|tail
    · rintro ⟨a,b⟩
      have sub := scan_subset fs (consume e s)
      have a' := sub a
      have b' := sub b
      unfold consume at a' b'
      by_cases allowed : e.1∈s ∧ e.2∈s
      · simp [allowed] at b'
      · simp [allowed] at a' b'
        exact allowed ⟨a',b'⟩
    · exact ih _ tail

lemma mem_partners {v u : ℕ} (up : 1≤u) (k : ℕ) (bound : u≤k) (e : (v+u).Prime) :
    (v,u) ∈ partners v k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : u=k+1
    · subst u;simp [partners,e]
    · have parent := ih (by omega)
      simp only [partners];split <;> simp [parent]

lemma mem_order {v u : ℕ} (up : 1≤u) (uv : u<v) (n : ℕ) (vn : v≤n) (e : (v+u).Prime) :
    (v,u)∈order n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : v=n+1
    · subst v;exact List.mem_append_left _ (mem_partners up n (by omega) e)
    · exact List.mem_append_right _ (ih (by omega))

/-- The two single-deletion scans give a sufficient repair test. If their
vacancies are distinct and have prime sum, the canonical scan after both
deletions succeeds. -/
theorem repair_by_edge {n : ℕ} {s : Finset ℕ} (bounds : ∀ w∈s, 1≤w ∧ w≤n)
    (paired : Paired s) {x y : ℕ} (xm : x∈s) (ym : y∈s) (ne : x≠y)
    {u v : ℕ} (first : scan (order n) (s.erase x)={u})
    (second : scan (order n) (s.erase y)={v}) (uv : u≠v) (edge : (u+v).Prime) :
    Paired ((s.erase x).erase y) := by
  have distinct (e : Edge) (m : e∈order n) := (order_ends n e m).1.ne.symm
  have zero := (canonical_iff n s bounds).mp paired
  obtain ⟨u',us,yes|⟨w,_,two⟩⟩ := two_vacancies distinct zero xm ym ne
  · exact (canonical_iff n _ (fun w m => bounds w (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).2)).mpr yes
  rw [first,Finset.singleton_inj] at us
  subst u'
  obtain ⟨v',vs,no|⟨w',_,more⟩⟩ := two_vacancies distinct zero ym xm ne.symm
  · rw [Finset.erase_right_comm] at no
    exact (canonical_iff n _ (fun w m => bounds w (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).2)).mpr no
  rw [second,Finset.singleton_inj] at vs
  subst v'
  rw [Finset.erase_right_comm] at more
  let R := (s.erase x).erase y
  have both : u∈scan (order n) R ∧ v∈scan (order n) R := ⟨by rw [two];simp,
    by rw [more];simp⟩
  have shrink : scan (order n) R ⊆ s :=
    (scan_subset _ R).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hu := bounds u (shrink both.1)
  have hv := bounds v (shrink both.2)
  rcases lt_or_gt_of_ne uv with lt|lt
  · exact (edge_excludes _ R (mem_order hu.1 lt n hv.2 (by rwa [Nat.add_comm])) ⟨both.2,both.1⟩).elim
  · exact (edge_excludes _ R (mem_order hv.1 lt n hu.2 edge) both).elim

#print axioms repair_by_edge
end RocheRestart.Vacancies
