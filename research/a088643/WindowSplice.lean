import Progress

namespace RocheRestart.WindowSplice
open OMA.S_oeis_a088643 (row build)

/-- The numbers in the common window that neither prefix has consumed. -/
def holes (w : ℕ) (seen : List ℕ) := Finset.Icc 0 w \ seen.toFinset

lemma mem_holes {w x : ℕ} {r : List ℕ} : x ∈ holes w r ↔ x ≤ w ∧ x ∉ r := by
  simp [holes]

lemma translate_left (k w : ℕ) (r : List ℕ) (x : ℕ) :
    x ∈ left (k+w) (r.map (k+·)) ↔
      (1 ≤ x ∧ x < k) ∨ (1 ≤ x ∧ ∃ i ∈ holes w r, x = k+i) := by
  rw [mem_left]
  constructor
  · rintro ⟨pos,bound,free⟩
    by_cases lo : x < k
    · exact Or.inl ⟨pos,lo⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k≤x by omega)
      exact Or.inr ⟨pos,i,mem_holes.mpr ⟨by omega,fun m => free (List.mem_map.mpr ⟨i,m,rfl⟩)⟩,rfl⟩
  · rintro (⟨pos,lo⟩|⟨pos,i,h,rfl⟩)
    · exact ⟨pos,by omega,fun m => by obtain ⟨j,_,e⟩ := List.mem_map.mp m; omega⟩
    · obtain ⟨hi,free⟩ := mem_holes.mp h
      refine ⟨pos,by omega,?_⟩
      simpa using free

/-- Two finite traces can certify equal omissions for the entire rows. Common
unvisited numbers may lie above their meeting point. Only prime sums inside
the displayed window need to be checked. -/
theorem same_omissions (k w v : ℕ) (hk : 1 ≤ k) (vw : v ≤ w)
    (good : ℕ → Bool)
    (agree : ∀ i < w, ∀ j ≤ w, i ≠ j → (good (i+j) = true ↔ (2*k+(i+j)).Prime))
    (ys zs : List ℕ)
    (big : BandTrace w good [w] ys = true)
    (small : BandTrace v good [v] zs = true)
    (leftovers : holes w (w::ys) = holes v (v::zs))
    (tip : (w::ys).getLast! = (v::zs).getLast!)
    (align : ys.length + v = zs.length + w)
    (enough : zs.length ≤ k+v) :
    left (k+w) (row (k+w)) = left (k+v) (row (k+v)) := by
  let r := (w::ys).map (k+·)
  let s := (v::zs).map (k+·)
  have l := band_sound k w hk good agree [w] ys (by simp) (by simp) big
  have h := band_sound k v hk good
    (fun i hi j hj ne => agree i (by omega) j (by omega) ne)
    [v] zs (by simp) (by simp) small
  change build (k+w) ys.length [k+w] = r at l
  change build (k+v) zs.length [k+v] = s at h
  have eq : left (k+w) r = left (k+v) s := by
    ext x
    exact (translate_left k w _ x).trans (by rw [leftovers, ←translate_left])
  have last : r.getLast! = s.getLast! := by
    have mapped (u : List ℕ) (ne : u ≠ []) :
        (u.map (k+·)).getLast! = k+u.getLast! := by
      simp [List.getLast?_eq_some_getLast ne, List.getLast?_map]
    exact (mapped _ (by simp)).trans ((congrArg (k+·) tip).trans (mapped _ (by simp)).symm)
  let f := k+v-zs.length
  have a : ys.length + f = k+w := by dsimp [f]; omega
  have b : zs.length + f = k+v := by dsimp [f]; omega
  have transfer := build_same_left f (n:=k+w) (k:=k+v) (r:=r) (s:=s)
    (by simp [r]) (by simp [s]) eq last
  rwa [←l,←h,←build_add,←build_add,a,b] at transfer

theorem complete_iff {n m : ℕ} (hn : 1≤n) (hm : 1 ≤ m)
    (same : left n (row n) = left m (row m)) :
    (row n).toFinset = Finset.Icc 1 n ↔ (row m).toFinset = Finset.Icc 1 m := by
  have covers (a : ℕ) (ha : 1≤a) :
      (row a).toFinset = Finset.Icc 1 a ↔ left a (row a) = ∅ := by
    constructor
    · intro h; simp [left,h]
    · intro h; ext u
      simp only [List.mem_toFinset,Finset.mem_Icc]
      constructor
      · exact build_bounds (n:=a) (f:=a) (r:=[a]) (by simp [ha]) u
      · intro b; by_contra missing
        have bad := (mem_left (r:=row a)).mpr ⟨b.1,b.2,missing⟩
        simp [h] at bad
  rw [covers n hn,covers m hm,same]

#print axioms same_omissions
end RocheRestart.WindowSplice
