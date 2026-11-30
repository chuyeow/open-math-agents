import ReversedDetour

namespace RocheRestart.FourGap
open OMA.S_oeis_a088643 (next build row)
open ReversedDetour (pairs pairs_mem pairs_tip walk_pairs by_sum)

/-- A four-unit gap below the largest prime, followed by a two-unit gap.
The two values of t distinguish the odd displacements modulo four. -/
structure Pattern (k h t : ℕ) : Prop where
  branch : t=0 ∨ t=1
  floor_pos : 1 ≤ k
  blocks_pos : 1 ≤ h
  high : (2*k+4*h+9+2*t).Prime
  second : (2*k+4*h+5+2*t).Prime
  third : (2*k+4*h+3+2*t).Prime
  cap : ∀ q, q.Prime → q < 2*(k+4*h+5+2*t) → q ≤ 2*k+4*h+5+2*t ∨ q=2*k+4*h+9+2*t

/-- Both sweeps resolve into four finite arithmetic progressions. -/
theorem sweep_trace (k h t : ℕ) (P : Pattern k h t) :
    let n := k+4*h+5+2*t
    ∃ r, build n (4*h+3) [n]=r ∧ r.getLast! = k+2 ∧
      ∀ z, z∈r ↔ (∃ j≤h, z=k+4+4*j) ∨ (∃ j≤h+1, z=k+1+2*t+4*j) ∨
        (∃ j≤h, z=k+2+4*j) ∨ (∃ j < h, z=k+7+2*t+4*j) := by
  let n := k+4*h+5+2*t
  let m := k+4
  have kp := P.floor_pos
  have hp := P.blocks_pos
  have branch := P.branch
  have tb : t≤1 := by omega
  obtain ⟨pre,first,seen⟩ := arbitrary_opening n m 4 (by dsimp [m]; omega)
    (by dsimp [n,m];omega) (by decide) (by decide)
    (by simpa only [show n+m=2*k+4*h+9+2*t by dsimp [n,m];omega] using P.high)
    (by simpa only [show n+m-4=2*k+4*h+5+2*t by dsimp [n,m];omega] using P.second)
    (fun q prime bound => by
      simpa only [show n+m=2*k+4*h+9+2*t by dsimp [n,m];omega,
        show 2*k+4*h+9+2*t-4=2*k+4*h+5+2*t by omega] using P.cap q prime bound)
    (h+1) (by dsimp [n];omega) (by dsimp [n,m];omega)
  have tip : n-4*(h+1)=k+1+2*t := by dsimp [n];omega
  rw [tip] at first
  have seen' (z : ℕ) : z∈pre ↔ ∃ j≤h, z=k+5+2*t+4*j ∨ z=k+4+4*j := by
    rw [seen]
    dsimp [n,m]
    constructor
    · rintro ⟨j,hi,e|e⟩
      · exact ⟨h-j,by omega,Or.inl (by omega)⟩
      · exact ⟨j,by omega,Or.inr (by omega)⟩
    · rintro ⟨j,hi,e|e⟩
      · exact ⟨h-j,by omega,Or.inl (by omega)⟩
      · exact ⟨j,by omega,Or.inr (by omega)⟩
  let A := fun i => k+2+4*(h-i)
  let B := fun i => k+7+2*t+4*i
  let start := (pre++[k+1+2*t])++[A 0]
  have start_last : start.getLast! = A 0 := by simp [start]
  have start_mem (z : ℕ) : z∈start ↔ z∈pre ∨ z=k+1+2*t ∨ z=A 0 := by
    simp [start]
  have top_mem : n-1-2*t∈pre := (seen' _).mpr ⟨h,le_rfl,Or.inr (by dsimp [n];omega)⟩
  have turn : next n (pre++[k+1+2*t])=some (A 0) := by
    apply by_sum (x:=k+1+2*t) (by simp) (by dsimp [A];omega) (by dsimp [A,n];omega)
    · simp only [List.mem_append,List.mem_singleton,seen',not_or]
      dsimp [A]
      constructor
      · rintro ⟨j,_,e|e⟩ <;> (rcases branch with b0|b1 <;> omega)
      · omega
    · simpa only [show (k+1+2*t)+A 0=2*k+4*h+3+2*t by dsimp [A];omega] using P.third
    · intro z gt zn edge
      have cases := P.cap _ edge (by dsimp [n] at *;omega)
      have odd := edge.eq_two_or_odd
      have eq : z=n-1-2*t := by dsimp [n,A] at *; omega
      exact List.mem_append_left _ (eq ▸ top_mem)
  have steps (i : ℕ) (ih : i < h) :
      let s := start++pairs A B i
      next n s=some (B i) ∧ next n (s++[B i])=some (A (i+1)) := by
    let s := start++pairs A B i
    have st : s.getLast!=A i := pairs_tip start A B i start_last
    have mem (z : ℕ) : z∈s ↔ (z∈pre ∨ z=k+1+2*t ∨ z=A 0) ∨
        ∃ j < i, z=B j ∨ z=A (j+1) := by
      simp only [s,List.mem_append,start_mem,pairs_mem]
    have a_mem : A i ∈ s := by
      apply (mem _).mpr
      cases i with
      | zero => exact Or.inl (Or.inr (Or.inr rfl))
      | succ j => exact Or.inr ⟨j,by omega,Or.inr rfl⟩
    constructor
    · apply by_sum st (by dsimp [B];omega) (by dsimp [n,B];omega)
      · rw [mem,seen']
        dsimp [A,B]
        rintro ((⟨j,b,e|e⟩|e|e)|⟨j,b,e|e⟩) <;> (rcases branch with b0|b1 <;> omega)
      · simpa only [show A i+B i=2*k+4*h+9+2*t by dsimp [A,B];omega] using P.high
      · intro z gt zn edge
        have c := P.cap _ edge (by dsimp [n,A] at *;omega)
        dsimp [A,B] at *
        omega
    · apply by_sum (x:=B i) (by simp) (by dsimp [A];omega) (by dsimp [n,A];omega)
      · change A (i+1) ∉ s++[B i]
        rw [List.mem_append,List.mem_singleton,mem,seen']
        dsimp [A,B]
        rintro (((⟨j,b,e|e⟩|e|e)|⟨j,b,e|e⟩)|e) <;> (rcases branch with b0|b1 <;> omega)
      · simpa only [show B i+A (i+1)=2*k+4*h+5+2*t by dsimp [A,B];omega] using P.second
      · intro z gt zn edge
        have c := P.cap _ edge (by dsimp [n,B] at *;omega)
        have eq : z=A i := by dsimp [A,B] at *;omega
        exact List.mem_append_left _ (eq ▸ a_mem)
  let r := start++pairs A B h
  have count : 4*h+3=2*(h+1)+1+2*h := by omega
  refine ⟨r,?_,?_,?_⟩
  · rw [count,build_add,build_add,first]
    have one : build n 1 (pre++[k+1+2*t])=start := by simp [build,turn,start]
    rw [one]
    exact walk_pairs n h A B start steps
  · change (start++pairs A B h).getLast! = k+2
    rw [pairs_tip start A B h start_last]
    simp [A]
  · intro z
    simp only [r,List.mem_append,start_mem,seen',pairs_mem]
    dsimp [A,B]
    constructor
    · rintro ((⟨j,b,e|e⟩|e|e)|⟨j,b,e|e⟩)
      · exact Or.inr (Or.inl ⟨j+1,by omega,by omega⟩)
      · exact Or.inl ⟨j,b,e⟩
      · exact Or.inr (Or.inl ⟨0,by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h,le_rfl,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j,b,e⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h-(j+1),by omega,e⟩))
    · rintro (⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩)
      · exact Or.inl (Or.inl ⟨j,b,Or.inr e⟩)
      · by_cases eq : j=0
        · exact Or.inl (Or.inr (Or.inl (by omega)))
        · exact Or.inl (Or.inl ⟨j-1,by omega,Or.inl (by omega)⟩)
      · by_cases eq : j=h
        · exact Or.inl (Or.inr (Or.inr (by omega)))
        · exact Or.inr ⟨h-j-1,by omega,Or.inr (by omega)⟩
      · exact Or.inr ⟨j,b,Or.inl e⟩

/-- Exact upper survivors after the sweeps in residue class 1 modulo four. -/
theorem two_sweeps_1 (k h : ℕ) (P : Pattern k h 0) :
    let n := k+4*h+5
    ∃ r, build n (4*h+3) [n]=r ∧ r.getLast! = k+2 ∧
      ∀ z, z∈r ↔ k < z ∧ z≤n ∧ z≠k+3 := by
  obtain ⟨r,steps,tip,trace⟩ := sweep_trace k h 0 P
  have hh := P.blocks_pos
  have hk := P.floor_pos
  have sz : k+4*h+5+2*0=k+4*h+5 := by omega
  rw [sz] at steps
  refine ⟨r,steps,tip,?_⟩
  intro z
  rw [trace]
  constructor
  · rintro (⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩) <;> omega
  · intro range
    let j := (z-k)/4
    have ar := Nat.mod_add_div (z-k) 4
    have mod := Nat.mod_lt (z-k) (by decide : 0<4)
    change (z-k)%4+4*j=z-k at ar
    by_cases c0 : (z-k)%4=0
    · exact Or.inl ⟨j-1,by omega,by omega⟩
    by_cases c1 : (z-k)%4=1
    · exact Or.inr (Or.inl ⟨j,by omega,by omega⟩)
    by_cases c2 : (z-k)%4=2
    · exact Or.inr (Or.inr (Or.inl ⟨j,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨j-1,by omega,by omega⟩)))

/-- Exact upper survivors after the sweeps in residue class 3 modulo four. -/
theorem two_sweeps_3 (k h : ℕ) (P : Pattern k h 1) :
    let n := k+4*h+7
    ∃ r, build n (4*h+3) [n]=r ∧ r.getLast! = k+2 ∧
      ∀ z, z∈r ↔ k+1 < z ∧ z≤n ∧ z≠k+5 ∧ z≠n-1 := by
  obtain ⟨r,steps,tip,trace⟩ := sweep_trace k h 1 P
  have hh := P.blocks_pos
  have hk := P.floor_pos
  have sz : k+4*h+5+2*1=k+4*h+7 := by omega
  rw [sz] at steps
  refine ⟨r,steps,tip,?_⟩
  intro z
  rw [trace]
  constructor
  · rintro (⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩|⟨j,b,e⟩) <;> omega
  · intro range
    let j := (z-k)/4
    have ar := Nat.mod_add_div (z-k) 4
    have mod := Nat.mod_lt (z-k) (by decide : 0<4)
    change (z-k)%4+4*j=z-k at ar
    by_cases c0 : (z-k)%4=0
    · exact Or.inl ⟨j-1,by omega,by omega⟩
    by_cases c1 : (z-k)%4=1
    · exact Or.inr (Or.inr (Or.inr (⟨j-2,by omega,by omega⟩)))
    by_cases c2 : (z-k)%4=2
    · exact Or.inr (Or.inr (Or.inl ⟨j,by omega,by omega⟩))
    · exact Or.inr (Or.inl ⟨j,by omega,by omega⟩)

/-- The last two prime edges close the interval, giving the exact smaller row. -/
theorem restart_one (k h : ℕ) (P : Pattern k h 0) (a : (2*k+5).Prime) (b : (2*k+3).Prime) :
    let n := k+4*h+5
    ∃ pre, (∀ z, z∈pre ↔ k < z ∧ z≤n) ∧ row n=pre++row k := by
  let n := k+4*h+5
  obtain ⟨r,run,last,mem⟩ := two_sweeps_1 k h P
  have pos := P.floor_pos
  have blocks := P.blocks_pos
  have nextA : next n r=some (k+3) := by
    apply by_sum last (by omega) (by dsimp [n];omega)
    · rw [mem];omega
    · simpa only [show k+2+(k+3)=2*k+5 by omega] using a
    · intro z lt zn _
      exact (mem z).mpr (by dsimp [n] at *;omega)
  have nextB : next n (r++[k+3])=some k := by
    apply by_sum (x:=k+3) (by simp) pos (by dsimp [n];omega)
    · simp only [List.mem_append,List.mem_singleton,mem];omega
    · simpa only [show k+3+k=2*k+3 by omega] using b
    · intro z lt zn _
      simp only [List.mem_append,List.mem_singleton,mem]
      dsimp [n] at *
      omega
  let pre := r++[k+3]
  have before (z : ℕ) : z∈pre ↔ k < z ∧ z≤n := by
    simp only [pre,List.mem_append,List.mem_singleton,mem]
    dsimp [n];omega
  refine ⟨pre,before,row_restart (n:=n) (by dsimp [n];omega) before ?_⟩
  rw [show n-k=4*h+3+1+1 by dsimp [n];omega,build_add,build_add,run]
  simp [build,nextA,nextB,pre]

/-- In the other residue class a single prime at the lower end suffices. -/
theorem restart_three (k h : ℕ) (P : Pattern k h 1) (lower : (2*k+7).Prime) :
    let n := k+4*h+7
    ∃ pre, (∀ z, z∈pre ↔ k+1 < z ∧ z≤n) ∧ row n=pre++row (k+1) := by
  let n := k+4*h+7
  obtain ⟨r,built,tip,mem⟩ := two_sweeps_3 k h P
  have pos := P.floor_pos
  have blocks := P.blocks_pos
  have first : next n r=some (k+5) := by
    apply by_sum tip (by omega) (by dsimp [n];omega)
    · rw [mem];omega
    · simpa only [show k+2+(k+5)=2*k+7 by omega] using lower
    · intro z gt zn edge
      apply (mem _).mpr
      have odd := edge.eq_two_or_odd
      dsimp [n] at *;omega
  have second : next n (r++[k+5])=some (n-1) := by
    apply by_sum (x:=k+5) (by simp) (by dsimp [n];omega) (by dsimp [n];omega)
    · simp only [List.mem_append,List.mem_singleton,mem]
      dsimp [n];omega
    · simpa only [show k+5+(n-1)=2*k+4*h+9+2*1 by dsimp [n];omega] using P.high
    · omega
  have third : next n ((r++[k+5])++[n-1])=some (k+1) := by
    apply by_sum (x:=n-1) (by simp) (by omega) (by dsimp [n];omega)
    · simp only [List.mem_append,List.mem_singleton,mem]
      dsimp [n];omega
    · simpa only [show (n-1)+(k+1)=2*k+4*h+5+2*1 by dsimp [n];omega] using P.second
    · intro z gt zn _
      simp only [List.mem_append,List.mem_singleton,mem]
      dsimp [n] at *;omega
  let pre := (r++[k+5])++[n-1]
  have before (z : ℕ) : z∈pre ↔ k+1 < z ∧ z≤n := by
    simp only [pre,List.mem_append,List.mem_singleton,mem]
    dsimp [n];omega
  refine ⟨pre,before,row_restart (n:=n) (by dsimp [n];omega) before ?_⟩
  rw [show n-(k+1)=4*h+3+1+1+1 by dsimp [n];omega,build_add,build_add,build_add,built]
  simp only [build,first,second,third,pre]

/-- Two lower twins also close the second residue class, with a different
order of the final four entries. -/
theorem restart_three_twins (k h : ℕ) (P : Pattern k h 1)
    (a : (2*k+3).Prime) (b : (2*k+5).Prime) :
    let n := k+4*h+7
    ∃ pre, (∀ z, z∈pre ↔ k < z ∧ z≤n) ∧ row n=pre++row k := by
  let n := k+4*h+7
  obtain ⟨r,built,tip,mem⟩ := two_sweeps_3 k h P
  have pos := P.floor_pos
  have blocks := P.blocks_pos
  have not_three (v : ℕ) (p : v.Prime) (gt : 3 < v) : v%3≠0 := by
    intro eq
    rcases (Nat.dvd_prime p).mp (Nat.dvd_of_mod_eq_zero eq) with small|same <;> omega
  have comp : ¬(2*k+7).Prime := by
    intro c
    have h₁ := not_three _ a (by omega)
    have h₂ := not_three _ b (by omega)
    have h₃ := not_three _ c (by omega)
    have bound := Nat.mod_lt (2*k) (by decide : 0 < 3)
    interval_cases q : (2*k)%3 <;> simp [Nat.add_mod,q] at h₁ h₂ h₃
  have first : next n r=some (k+1) := by
    apply by_sum tip (by omega) (by dsimp [n];omega)
    · rw [mem];omega
    · simpa only [show k+2+(k+1)=2*k+3 by omega] using a
    · intro z gt zn edge
      apply (mem _).mpr
      have ex : z≠k+5 := by
        rintro rfl
        exact comp (by rwa [show k+2+(k+5)=2*k+7 by omega] at edge)
      have odd := edge.eq_two_or_odd
      dsimp [n] at *;omega
  have second : next n (r++[k+1])=some (n-1) := by
    apply by_sum (x:=k+1) (by simp) (by dsimp [n];omega) (by dsimp [n];omega)
    · simp only [List.mem_append,List.mem_singleton,mem]
      dsimp [n];omega
    · simpa only [show k+1+(n-1)=2*k+4*h+5+2*1 by dsimp [n];omega] using P.second
    · omega
  let mid := (r++[k+1])++[n-1]
  have seen (z : ℕ) : z∈mid ↔ k < z ∧ z≤n ∧ z≠k+5 := by
    simp only [mid,List.mem_append,List.mem_singleton,mem]
    dsimp [n];omega
  have third : next n mid=some (k+5) := by
    apply by_sum (x:=n-1) (by simp [mid]) (by omega) (by dsimp [n];omega)
    · rw [seen];omega
    · simpa only [show (n-1)+(k+5)=2*k+4*h+9+2*1 by dsimp [n];omega] using P.high
    · intro z lt zn _
      exact (seen _).mpr (by omega)
  let pre := mid++[k+5]
  have before (z : ℕ) : z∈pre ↔ k < z ∧ z≤n := by
    rw [show pre=mid++[k+5] from rfl,List.mem_append,List.mem_singleton,seen]
    dsimp [n];omega
  have last : next n pre=some k := by
    apply by_sum (x:=k+5) (by simp [pre]) pos (by dsimp [n];omega)
    · rw [before];omega
    · simpa only [show k+5+k=2*k+5 by omega] using b
    · intro z lt zn _
      exact (before _).mpr (by omega)
  refine ⟨pre,before,row_restart (n:=n) (by dsimp [n];omega) before ?_⟩
  rw [show n-k=4*h+3+1+1+1+1 by dsimp [n];omega,build_add,build_add,build_add,build_add,built]
  have mv : build n 1 (build n 1 r)=mid := by simp only [build,first,second,mid]
  rw [mv]
  have mv' : build n 1 mid=pre := by simp only [build,third,pre]
  rw [mv']
  simp only [build,last]

#print axioms two_sweeps_1
#print axioms two_sweeps_3
#print axioms restart_one
#print axioms restart_three
#print axioms restart_three_twins
end RocheRestart.FourGap
