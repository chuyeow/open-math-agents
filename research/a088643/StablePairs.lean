import FirstCut

namespace RocheRestart.StablePairs
open OMA.S_oeis_a088643 (row next build)
open RocheRestart.FirstCut (active)

/-- Pair the greatest remaining vertex with its greatest remaining prime-sum
neighbor and remove both. A derivation means that this procedure pairs the whole set. -/
inductive Paired : Finset ℕ → Prop
  | empty : Paired ∅
  | pair {s : Finset ℕ} {v u : ℕ} (below : u<v) (free : u ∉ s)
      (top : ∀ z ∈ s, z<v) (edge : (v+u).Prime)
      (best : ∀ z ∈ s, (v+z).Prime → z ≤ u) (rest : Paired s) :
      Paired (insert v (insert u s))

/-- Remove a whole reflected band around the same maximal prime. -/
private theorem mirror_band (s : Finset ℕ) (good : Paired s) (p bound : ℕ)
    (prime : p.Prime) (odd : p%2=1)
    (cap : ∀ q, q.Prime → q<2*bound → q≤p) (v u : ℕ)
    (sum : v+u=p) (hi : v≤bound) (small : ∀ z ∈ s, z<u) :
    Paired (s ∪ Finset.Icc u v) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases done : v<u
    · simpa [Finset.Icc_eq_empty_of_lt done] using good
    have uv : u<v := by omega
    let t := s ∪ Finset.Icc (u+1) (v-1)
    have rest : Paired t := ih (v-1) (by omega) (u+1) (by omega) (by omega)
      (fun z zm => by have := small z zm;omega)
    have boundT {z} (zm : z ∈ t) : z<v := by
      rcases Finset.mem_union.mp zm with m|m
      · exact (small z m).trans uv
      · have := (Finset.mem_Icc.mp m).2;omega
    have notU : u ∉ t := by
      intro m
      rcases Finset.mem_union.mp m with m|m
      · exact (Nat.lt_irrefl u) (small _ m)
      · have := (Finset.mem_Icc.mp m).1;omega
    have eq : insert v (insert u t)=s ∪ Finset.Icc u v := by
      ext z
      by_cases m : z∈s
      · simp [t,m]
      · simp [t,m]; omega
    rw [←eq]
    apply Paired.pair uv notU (fun _ m => boundT m) (sum ▸ prime) _ rest
    intro z zm zPrime
    have := boundT zm
    have := cap _ zPrime (by omega)
    omega

/-- The two initial intervals needed by the alternating greedy row both
have a complete canonical pairing at every even cardinality. -/
theorem interval_paired (a : ℕ) (start : a=1 ∨ a=2) (n : ℕ) (parity : n%2 ≠ a%2) :
    Paired (Finset.Icc a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n<a
    · simpa [Finset.Icc_eq_empty_of_lt empty] using Paired.empty
    have two : 2≤n := by rcases start with e|e <;> omega
    obtain ⟨lo,hi,prime,cap⟩ := topPrime_spec n two
    let p := topPrime n
    let l := p-n
    have odd := prime.eq_two_or_odd
    have po : p%2=1 := by dsimp [p];omega
    have al : a≤l := by dsimp [l,p];rcases start with e|e <;> omega
    have ln : l<n := by dsimp [l,p];omega
    have arith : n+l=p := by dsimp [l,p];omega
    have lt : l-1<n := by omega
    have par : (l-1)%2≠a%2 := by rcases start with e|e <;> omega
    have lower := ih (l-1) lt par
    have s := mirror_band _ lower p n prime po cap n l arith le_rfl
      (by intro z m;have := (Finset.mem_Icc.mp m).2;rcases start with e|e <;> omega)
    have joint : Finset.Icc a (l-1) ∪ Finset.Icc l n=Finset.Icc a n := by
      ext z;simp only [Finset.mem_union,Finset.mem_Icc];omega
    rwa [joint] at s

lemma paired_neighbor {s : Finset ℕ} (ok : Paired s) (x : ℕ) (xm : x ∈ s) :
    ∃ z ∈ s, z ≠ x ∧ (z+x).Prime := by
  induction ok with
  | empty => simp at xm
  | @pair s v u uv _ _ edge _ rest ih =>
    rcases Finset.mem_insert.mp xm with rfl|m
    · exact ⟨u,by simp,by omega,by rwa [Nat.add_comm]⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨v,by simp,by omega,edge⟩
    obtain ⟨z,zm,ne,pr⟩ := ih m
    exact ⟨z,by simp [zm],ne,pr⟩

#print axioms interval_paired

def Favorite (s : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ w ∈ s, w ≠ x → (x+w).Prime → w ≤ y

lemma favorite_subset {s t : Finset ℕ} {x y : ℕ} (fav : Favorite s x y) (sub : t ⊆ s) :
    Favorite t x y := fun z m => fav z (sub m)

/-- Removing a pair of mutually greatest neighbors preserves the canonical
pairing even if other vertices are greater than both of them. -/
theorem delete_mutual {s : Finset ℕ} (good : Paired s) (x y : ℕ)
    (xm : x ∈ s) (ym : y ∈ s) (ne : x ≠ y) (edge : (x+y).Prime)
    (fx : Favorite s x y) (fy : Favorite s y x) : Paired ((s.erase x).erase y) := by
  induction good with
  | empty => simp at xm
  | @pair s v u uv free top ve best rest ih =>
    let full := insert v (insert u s)
    have vm : v ∈ full := Finset.mem_insert_self _ _
    have um : u ∈ full := by simp [full]
    have vn : v ∉ s := fun m => (Nat.lt_irrefl v) (top v m)
    have below {z} (m : z ∈ full) (neq : z ≠ v) : z < v := by
      rcases Finset.mem_insert.mp ((Finset.mem_insert.mp m).resolve_left neq) with rfl|h
      · exact uv
      · exact top z h
    have rootPartner {z} (m : z ∈ full) (neq : z ≠ v) (e : (v+z).Prime)
        (fav : Favorite full v z) : z=u := by
      have uz := fav u um (by omega) ve
      rcases Finset.mem_insert.mp ((Finset.mem_insert.mp m).resolve_left neq) with rfl|zmem
      · rfl
      · exact Nat.le_antisymm (best _ zmem e) uz
    by_cases xv : x=v
    · subst x
      have yu := rootPartner ym ne.symm edge fx
      subst y
      simpa [Finset.erase_insert_of_ne,free,vn,ne,ne.symm] using rest
    by_cases yv : y=v
    · subst y
      have xu := rootPartner xm ne (by rwa [Nat.add_comm]) fy
      subst x
      rw [Finset.erase_right_comm]
      simpa [Finset.erase_insert_of_ne,free,vn,ne,ne.symm] using rest
    have xu : x ≠ u := by
      intro e
      have le := fx v vm (Ne.symm xv) (by simpa [e,Nat.add_comm] using ve)
      have := below ym yv
      omega
    have yu : y ≠ u := by
      intro e
      have le := fy v vm (Ne.symm yv) (by simpa [e,Nat.add_comm] using ve)
      have := below xm xv
      omega
    have sub : s ⊆ full := fun _ m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)
    have xs := (Finset.mem_insert.mp ((Finset.mem_insert.mp xm).resolve_left xv)).resolve_left xu
    have ys := (Finset.mem_insert.mp ((Finset.mem_insert.mp ym).resolve_left yv)).resolve_left yu
    have reduced := ih xs ys (favorite_subset fx sub) (favorite_subset fy sub)
    have shrink : (s.erase x).erase y ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have rebuilt := Paired.pair uv (fun m => free (shrink m))
      (fun z m => top z (shrink m)) ve (fun z m => best z (shrink m)) reduced
    simpa [Finset.erase_insert_of_ne,xv,(Ne.symm xv),yv,(Ne.symm yv),xu,xu.symm,yu,yu.symm] using rebuilt

#print axioms delete_mutual

/-- A mutually greatest pair may be inserted at its correct place in the
canonical pairing. All earlier vertices rank above both and prefer their
original partners. -/
theorem add_mutual {s : Finset ℕ} (good : Paired s) (x y : ℕ) (xy : y<x)
    (newX : x∉s) (newY : y∉s) (edge : (x+y).Prime)
    (fx : Favorite (insert x (insert y s)) x y)
    (fy : Favorite (insert x (insert y s)) y x) : Paired (insert x (insert y s)) := by
  induction good with
  | empty =>
    exact Paired.pair xy newY (by simp) edge (by simp) Paired.empty
  | @pair s v u uv free top ve best rest ih =>
    let t := insert v (insert u s)
    have vs : v∈t := Finset.mem_insert_self _ _
    have us : u∈t := by simp [t]
    have xt : x∉t := newX
    have yt : y∉t := newY
    have inside : s⊆t := fun _ m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)
    have big {w} (wm : w∈t) : w≤v := by
      rcases Finset.mem_insert.mp wm with rfl|m
      · exact le_rfl
      rcases Finset.mem_insert.mp m with rfl|m
      · exact uv.le
      · exact (top _ m).le
    by_cases high : v<x
    · exact Paired.pair xy yt (fun _ m => (big m).trans_lt high) edge
        (fun w wm => fx w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem wm))
          (fun e => xt (e ▸ wm))) (Paired.pair uv free top ve best rest)
    · have xv : x<v := lt_of_le_of_ne (by omega) (fun e => xt (e ▸ vs))
      have vfull : v ∈ insert x (insert y t) := by simp [vs]
      have noX : ¬(v+x).Prime := fun e =>
        (not_le_of_gt (xy.trans xv)) (fx v vfull (by omega) (by rwa [Nat.add_comm]))
      have noY : ¬(v+y).Prime := fun e =>
        (not_le_of_gt xv) (fy v vfull (by omega) (by rwa [Nat.add_comm]))
      have sub : insert x (insert y s) ⊆ insert x (insert y t) :=
        Finset.insert_subset_insert _ (Finset.insert_subset_insert _ inside)
      have built := ih (fun m => xt (inside m)) (fun m => yt (inside m))
        (favorite_subset fx sub) (favorite_subset fy sub)
      have ux : u ≠ x := fun e => xt (e ▸ us)
      have uy : u ≠ y := fun e => yt (e ▸ us)
      have keep : Paired (insert v (insert u (insert x (insert y s)))) := by
        apply Paired.pair uv (by simp [ux,uy,free]) _ ve _ built
        · intro w m
          rcases Finset.mem_insert.mp m with rfl|m
          · exact xv
          rcases Finset.mem_insert.mp m with rfl|m
          · exact xy.trans xv
          · exact top w m
        · intro w m e
          rcases Finset.mem_insert.mp m with rfl|m
          · exact (noX e).elim
          rcases Finset.mem_insert.mp m with rfl|m
          · exact (noY e).elim
          · exact best w m e
      simpa only [Finset.insert_comm] using keep

def opening (n : ℕ) (r : List ℕ) : Finset ℕ :=
  if r.getLast!%2=0 then active n r else (active n r).erase 1

def waiting (n : ℕ) (r : List ℕ) : Finset ℕ :=
  if r.getLast!%2=0 then (left n r).erase 1 else left n r

lemma initial_pairings (n : ℕ) (pos : 1≤n) : Paired (opening n [n]) ∧ Paired (waiting n [n]) := by
  have old : left n [n]=Finset.Icc 1 (n-1) := by
    ext z;simp only [mem_left,List.mem_singleton,Finset.mem_Icc];omega
  have erase (k : ℕ) : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext z;simp only [Finset.mem_erase,Finset.mem_Icc];omega
  simp only [opening,waiting,List.getLast!_eq_getLast?_getD,List.getLast?_singleton,Option.getD_some,
    FirstCut.starting n pos,old,erase]
  split_ifs with h
  · exact ⟨interval_paired 1 (Or.inl rfl) n (by omega),
      interval_paired 2 (Or.inr rfl) (n-1) (by omega)⟩
  · exact ⟨interval_paired 2 (Or.inr rfl) n (by omega),
      interval_paired 1 (Or.inl rfl) (n-1) (by omega)⟩

private theorem switched {n z : ℕ} {r : List ℕ} (rp : 1 ≤ r.getLast!)
    (rn : r ≠ []) (move : next n r=some z) :
    opening n (r++[z])=waiting n r ∧
    waiting n (r++[z])=((opening n r).erase r.getLast!).erase z := by
  obtain ⟨_,zp,free,edge⟩ := legal_next move
  have inR := mem_last_of_ne_nil rn
  have unequal : z ≠ r.getLast! := fun e => free (e ▸ inR)
  have parity := edge.eq_two_or_odd
  have notLeft : r.getLast! ∉ left n r := fun m => (mem_left.mp m).2.2 inR
  have eq1 : (active n r).erase r.getLast!=left n r := by exact Finset.erase_insert notLeft
  have eq2 : ((active n r).erase 1).erase r.getLast!=(left n r).erase 1 := by
    rw [Finset.erase_right_comm,eq1]
  simp only [opening,waiting,List.getLast!_eq_getLast?_getD (l:=r++[z]),
    List.getLast?_concat,Option.getD_some,FirstCut.after r move,left_step]
  by_cases e : r.getLast!%2=0
  · have o : z%2≠0 := by omega
    simp only [if_pos e,if_neg o,eq1,and_self]
  · have o : z%2=0 := by omega
    simp only [if_neg e,if_pos o,eq2,Finset.erase_right_comm (a:=z) (b:=1),and_self]

private lemma greedy_favorite {n z : ℕ} {r : List ℕ} (nr : n∈r) (move : next n r=some z) :
    Favorite (opening n r) r.getLast! z := by
  intro w wm ne prime
  have sub : opening n r ⊆ active n r := by unfold opening;split;exact fun _ h => h;exact Finset.erase_subset ..
  have free := (Finset.mem_insert.mp (sub wm)).resolve_left ne
  obtain ⟨w',eq,ge⟩ := choose_left nr free (by rwa [Nat.add_comm])
  exact Option.some.inj (eq.symm.trans move) ▸ ge

/-- The only canonical-pairing repair left after a greedy move is for the
case in which the new entry has a larger neighbor than the entry it just left.
Choosing 1 with values still unused must also be ruled out. -/
theorem original_of_repairs
    (repair : ∀ n f, 1≤n → f<n →
      let r := build n f [n]
      ∀ z, next n r=some z → Paired (opening n r) → Paired (waiting n r) →
        (z=1 → left n (r++[z])=∅) ∧
        (¬ Favorite (opening n r) z r.getLast! →
          Paired (((opening n r).erase r.getLast!).erase z))) :
    type_of% @OMA.S_oeis_a088643.main := by
  intro n pos
  have state (f : ℕ) (bound : f≤n) :
      let r := build n f [n]
      Paired (opening n r) ∧ Paired (waiting n r) ∧ (r.getLast!=1 → left n r=∅) := by
    induction f with
    | zero =>
      obtain ⟨a,b⟩ := initial_pairings n pos
      refine ⟨a,b,?_⟩
      simp only [build,List.getLast!_eq_getLast?_getD,List.getLast?_singleton,Option.getD_some]
      rintro rfl
      ext u;simp [mem_left];omega
    | succ f ih =>
      let r := build n f [n]
      obtain ⟨a,b,one⟩ := ih (by omega)
      change Paired (opening n r) at a
      change Paired (waiting n r) at b
      change r.getLast!=1 → left n r=∅ at one
      have nr : n∈r := mem_build (by simp)
      have tip := mem_last_of_ne_nil (List.ne_nil_of_mem nr)
      obtain ⟨rp,_⟩ := build_bounds (n:=n) (f:=f) (r:=[n]) (by simp [pos]) _ tip
      rw [FirstCut.next_time]
      cases mv : next n r with
      | none =>
        exact ⟨a,b,one⟩
      | some z =>
        obtain ⟨zn,zp,fresh,edge⟩ := legal_next mv
        have zm := (mem_left (r:=r) (n:=n)).mpr ⟨zp,zn.le,fresh⟩
        have tne : r.getLast! ≠ 1 := by intro e;simp [one e] at zm
        have diff : r.getLast! ≠ z := fun e => fresh (e ▸ tip)
        have parity := edge.eq_two_or_odd
        obtain ⟨opening_eq,waiting_eq⟩ := switched rp (List.ne_nil_of_mem nr) mv
        obtain ⟨last,fix⟩ := repair n f pos (by omega) z mv a b
        change Paired (opening n (r++[z])) ∧ Paired (waiting n (r++[z])) ∧ _
        rw [opening_eq,waiting_eq]
        refine ⟨b,?_,by simpa using last⟩
        by_cases back : Favorite (opening n r) z r.getLast!
        · have tmem : r.getLast!∈opening n r := by
            unfold opening;split
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_erase.mpr ⟨tne,Finset.mem_insert_self _ _⟩
          have zmem : z∈opening n r := by
            unfold opening;split
            · exact Finset.mem_insert_of_mem zm
            · rename_i h
              exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_insert_of_mem zm⟩
          exact delete_mutual a _ _ tmem zmem diff (by rwa [Nat.add_comm]) (greedy_favorite nr mv) back
        · exact fix back
  obtain ⟨paired,_,last⟩ := state n le_rfl
  change Paired (opening n (row n)) at paired
  change (row n).getLast!=1 → left n (row n)=∅ at last
  suffices done : left n (row n)=∅ by
    ext v
    simp only [List.mem_toFinset,Finset.mem_Icc]
    constructor
    · exact build_bounds (n:=n) (f:=n) (r:=[n]) (by simp [pos]) v
    · rintro ⟨vp,vn⟩
      by_contra miss
      have bad := (mem_left (r:=row n)).mpr ⟨vp,vn,miss⟩
      simp [done] at bad
  by_cases one : (row n).getLast!=1
  · exact last one
  have m : (row n).getLast!∈opening n (row n) := by
    unfold opening;split
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_erase.mpr ⟨one,Finset.mem_insert_self _ _⟩
  obtain ⟨z,zm,ne,edge⟩ := paired_neighbor paired _ m
  have sub : opening n (row n) ⊆ active n (row n) := by unfold opening;split;exact fun _ h => h;exact Finset.erase_subset ..
  have zleft := (Finset.mem_insert.mp (sub zm)).resolve_left ne
  have nr : n∈row n := mem_build (r:=[n]) (by simp)
  obtain ⟨w,eq,_⟩ := choose_left nr zleft edge
  rw [row_stopped] at eq
  contradiction

#print axioms original_of_repairs
end RocheRestart.StablePairs
