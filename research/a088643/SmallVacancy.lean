import Vacancies

namespace RocheRestart.SmallVacancy
open RocheRestart.Vacancies
open RocheRestart.StablePairs (Paired opening waiting)

/-- Extending the edge order above the maximum of the set has no effect. -/
lemma trim {k n : ℕ} (kn : k≤n) (s : Finset ℕ) (hi : ∀ w∈s, w≤k) :
    scan (order n) s=scan (order k) s := by
  induction n with
  | zero => have e : k=0 := by omega
            subst k;rfl
  | succ n ih =>
    by_cases eq : k=n+1
    · subst k;rfl
    · have idle := scan_idle (partners (n+1) n) s (by
        intro e m g
        have left := (partners_from m).1
        have := hi e.1 g;omega)
      change scan (partners (n+1) n ++ order n) s=_
      simp only [scan,List.foldl_append] at idle ⊢
      rw [idle];exact ih (by omega)

lemma scan_single (n b : ℕ) : scan (order n) {b}={b} := by
  suffices all : ∀ (es : List Edge), (∀ e∈es, e.1≠e.2) → scan es {b}={b} by
    exact all _ (fun e m => (order_ends n e m).1.ne.symm)
  intro es dis
  induction es with
  | nil => rfl
  | cons e es ih =>
    have no : ¬(e.1∈({b}:Finset ℕ) ∧ e.2∈({b}:Finset ℕ)) := by
      rintro ⟨u,v⟩
      exact (dis e (by simp)) ((Finset.mem_singleton.mp u).trans (Finset.mem_singleton.mp v).symm)
    change scan es (consume e {b})={b}
    rw [consume,if_neg no]
    exact ih (fun z m => dis z (by simp [m]))

/-- Inserting a new smallest vertex of its parity into a perfectly paired set
leaves exactly that vertex unmatched. -/
theorem minimum_vacancy {s : Finset ℕ} (good : Paired s) (b : ℕ) (bp : 1≤b)
    (low : ∀ w∈s, w%2=b%2 → b<w) (positive : ∀ w∈s, 1≤w)
    (n : ℕ) (bounds : ∀ w∈s, w≤n) (bn : b≤n) :
    scan (order n) (insert b s)={b} := by
  induction good generalizing n with
  | empty => simpa using scan_single n b
  | @pair s v u uv un top edge best rest ih =>
    let A := insert v (insert u s)
    let B := insert b A
    have vm : v∈A := Finset.mem_insert_self _ _
    have um : u∈A := by simp [A]
    have sub : s⊆A := fun _ m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)
    have up := positive _ um
    have parity := edge.eq_two_or_odd
    have opp : v%2≠u%2 := by omega
    have bv : b<v := by
      by_cases e : v%2=b%2
      · exact low _ vm e
      · have := low _ um (by omega);omega
    have different : b≠u := by intro e;subst b;exact (Nat.lt_irrefl u) (low _ um rfl)
    have vn := bounds _ vm
    have fullHigh (w) (wm : w∈B) : w≤v := by
      rcases Finset.mem_insert.mp wm with rfl|wm
      · omega
      rcases Finset.mem_insert.mp wm with rfl|wm
      · omega
      rcases Finset.mem_insert.mp wm with rfl|wm
      · omega
      · exact (top _ wm).le
    rw [trim vn B fullHigh]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
    have vm' : k+1∈B := Finset.mem_insert_of_mem vm
    have um' : u∈B := Finset.mem_insert_of_mem um
    rcases block_action (k+1) k (by omega) B vm' with ⟨_,bad⟩|⟨w,wm,_,wk,pr,win,act⟩
    · exact (bad u um' up (by omega) edge).elim
    have wu : w=u := by
      have uw := win u um' up (by omega) edge
      apply Nat.le_antisymm _ uw
      rcases Finset.mem_insert.mp wm with rfl|wm
      · have p := pr.eq_two_or_odd
        have := low _ um (by omega);omega
      rcases Finset.mem_insert.mp wm with eq|wm
      · omega
      rcases Finset.mem_insert.mp wm with rfl|wm
      · omega
      · exact best _ wm pr
    subst w
    have notV : k+1∉s := fun m => (Nat.lt_irrefl _) (top _ m)
    have reduced : (B.erase (k+1)).erase u=insert b s := by
      ext w
      simp only [B,A,Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨h₁,h₂,e|e|e|m⟩ <;> aesop
      · rintro (rfl|m)
        · exact ⟨different,by omega,Or.inl rfl⟩
        · exact ⟨fun e => un (e ▸ m), fun e => notV (e ▸ m),Or.inr (Or.inr (Or.inr m))⟩
    have step : scan (order (k+1)) B = scan (order k) (scan (partners (k+1) k) B) := by
      simp only [order,scan,List.foldl_append]
    rw [step,act,reduced]
    exact ih (fun w m => low w (sub m)) (fun w m => positive w (sub m)) k
      (fun w m => by have := top w m;omega) (by omega)

#print axioms minimum_vacancy
/-- At an even tip with 1 still unused, the first vacancy in the repair
test is known in advance. It is always 1, regardless of earlier holes. -/
theorem even_tip_vacancy {n : ℕ} {r : List ℕ} (even : r.getLast!%2=0)
    (rn : r≠[]) (one : 1∈left n r) (good : Paired (waiting n r)) :
    scan (order n) ((opening n r).erase r.getLast!)={1} := by
  have no : r.getLast!∉left n r := fun m => (mem_left.mp m).2.2 (mem_last_of_ne_nil rn)
  simp only [opening,waiting,if_pos even,FirstCut.active,Finset.erase_insert no] at good ⊢
  have bound (w) (wm : w∈(left n r).erase 1) := mem_left.mp (Finset.mem_erase.mp wm).2
  have apply_min := minimum_vacancy good 1 le_rfl (by
    intro w wm _
    have diff := (Finset.mem_erase.mp wm).1
    have := (bound w wm).1;omega) (fun w m => (bound w m).1) n
    (fun w m => (bound w m).2.1) (mem_left.mp one).2.1
  rwa [Finset.insert_erase one] at apply_min

/-- The smallest remaining even and odd numbers are the vacancies whenever
their joint deletion leaves a paired set. -/
theorem minimum_pair {s : Finset ℕ} {x y : ℕ} (good : Paired ((s.erase x).erase y))
    (ym : y∈s) (ne : y≠x) (low : ∀ w∈s.erase x, w%2=y%2 → y≤w)
    (n : ℕ) (bounds : ∀ w∈s, 1≤w ∧ w≤n) :
    scan (order n) (s.erase x)={y} := by
  have sub : (s.erase x).erase y ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have goal := minimum_vacancy good y (bounds _ ym).1 (by
    intro w m par
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp m
    exact lt_of_le_of_ne (low w mem par) different.symm)
    (fun w m => (bounds w (sub m)).1) n (fun w m => (bounds w (sub m)).2) (bounds _ ym).2
  rwa [Finset.insert_erase (Finset.mem_erase.mpr ⟨ne,ym⟩)] at goal

#print axioms even_tip_vacancy
end RocheRestart.SmallVacancy
