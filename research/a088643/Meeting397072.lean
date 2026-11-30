import WindowSplice

namespace RocheRestart.WindowSplice

/-- Two trajectories through a 117-number window rejoin with six upper
entries still unused. The same implication holds for every translation
having the indicated pattern of prime sums. -/
private def primePattern (s : ℕ) := Nat.testBit 916638396388536720426353737130320911950377588563939720756816457007104 s

private def largeMoves : List ℕ := [113,112,95,106,101,100,107,94,105,102,99,108,93,114,115,110,97,104,103,98,109,92,85,80,79,86,91,74,77,88,111,96,81,84,75,90,87,78,73,56,71,58,69,82,83,76,89,70,59,68,61,66,63,64,65,62,67,60,51,48,49,72,57,54,45,52,47,50,37,32,55,44,53,46,41,28,39,30,25,42,27,40,29,38,31,36,33,34,35,20,7,12,43,26,19,8,11,16,3,24,21,6,13,14,5,22,23,4,15,0]
private def smallMoves : List ℕ := [99,102,105,96,103,104,97,80,85,92,107,100,101,106,95,82,83,94,71,88,89,76,75,90,87,78,81,84,93,72,79,98,67,62,65,86,91,74,77,52,69,60,61,68,59,70,57,64,63,66,55,56,73,54,45,42,27,40,47,50,49,48,51,46,53,58,41,28,39,30,37,32,35,34,33,36,31,38,29,26,43,44,25,20,7,12,15,4,23,22,5,14,13,6,21,24,3,16,11,8,19,0]

set_option maxRecDepth 8192 in
private theorem largeOK : BandTrace 116 primePattern [116] largeMoves = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem smallOK : BandTrace 108 primePattern [108] smallMoves = true := by decide +kernel

theorem translated_meeting (k : ℕ) (pos : 1 ≤ k)
    (primes : ∀ s : Fin 232, primePattern s = true ↔ (2*k+s).Prime) :
    left (k+116) (OMA.S_oeis_a088643.row (k+116)) =
      left (k+108) (OMA.S_oeis_a088643.row (k+108)) := by
  refine same_omissions k 116 108 pos (by decide) primePattern ?_ largeMoves smallMoves largeOK smallOK ?_ ?_ ?_ ?_
  · intro i hi j hj _
    exact primes ⟨i+j, by omega⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change 102 ≤ k+108
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem meeting_397072 :
    left 397072 (OMA.S_oeis_a088643.row 397072) =
      left 397064 (OMA.S_oeis_a088643.row 397064) := by
  apply translated_meeting 396956 (by decide)
  rintro ⟨s,hs⟩
  change primePattern s = true ↔ (793912+s).Prime
  interval_cases s <;>
    first | exact iff_of_true (by decide) (by norm_num)
          | exact iff_of_false (by decide) (by norm_num)

#print axioms meeting_397072
end RocheRestart.WindowSplice
