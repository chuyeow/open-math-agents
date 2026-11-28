import OMAStatements.S_mo_134513

-- The star example was pointed out by Benoît Kloeckner on MathOverflow.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134513.main) := by
  intro claim
  let star := SimpleGraph.starGraph (0 : Fin 4)
  have imbalance : ∀ u v : Fin 4, star.Adj u v →
      Nat.dist (star.degree u) (star.degree v) = 2 := by decide
  rcases claim (Fin 4) star ⟨2, imbalance⟩ with hreg | hiso
  · obtain ⟨d, hd⟩ := hreg
    have equalDegrees := (hd.degree_eq 0).trans (hd.degree_eq 1).symm
    exact (by decide : star.degree 0 ≠ star.degree 1) equalDegrees
  · obtain ⟨iso⟩ := hiso
    have sameSize := Fintype.card_congr iso.toEquiv
    simp at sameSize
