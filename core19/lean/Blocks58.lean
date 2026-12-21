import Cyclic19
/-! The four blocked matrices in P5874 (indices 1..4) and the E5874
representative (index 0) as 19 row masks, with explicit permutations.
The separate reader checks correspondence to the emitted bit strings. -/
namespace K63.Puro.Red31.Core19
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
def rows58 : List (List Nat) := [
  [262192, 311296, 328192, 163844, 147584, 133376, 2054, 8197, 4099, 104, 26, 20992, 40992, 67600, 9280, 66816, 4232, 1537, 131520],
  [30, 262336, 163872, 2208, 608, 24577, 131329, 66561, 6160, 270592, 33032, 17920, 1092, 65556, 262156, 12416, 33282, 20482, 198656],
  [30, 262336, 163872, 2208, 608, 24577, 65793, 132097, 33808, 10496, 4616, 279552, 388, 262164, 65548, 20544, 34818, 12290, 197120],
  [30, 393344, 8384, 2208, 608, 263169, 4353, 98305, 133136, 270592, 24584, 34304, 132100, 71680, 4130, 266, 518, 49216, 81936],
  [30, 393344, 8384, 2208, 608, 1281, 266241, 98305, 139280, 264448, 135176, 41984, 18436, 70144, 1090, 522, 262, 81952, 49168]]
def toBlock : List (List Nat) := [
  [0, 4, 14, 6, 2, 16, 12, 5, 17, 10, 1, 18, 7, 13, 11, 9, 3, 15, 8],
  [5, 13, 16, 1, 6, 8, 11, 14, 2, 15, 7, 0, 4, 9, 18, 17, 12, 10, 3],
  [5, 14, 16, 1, 7, 10, 9, 13, 2, 15, 6, 0, 3, 11, 18, 17, 12, 8, 4],
  [7, 15, 8, 4, 5, 10, 13, 16, 1, 17, 6, 0, 3, 11, 9, 18, 14, 12, 2],
  [7, 16, 8, 4, 6, 12, 11, 15, 1, 17, 5, 0, 2, 13, 9, 18, 14, 10, 3]]
def fromBlock : List (List Nat) := [
  [0, 10, 4, 16, 1, 7, 3, 12, 18, 15, 9, 14, 6, 13, 2, 17, 5, 8, 11],
  [11, 3, 8, 18, 12, 0, 4, 10, 5, 13, 17, 6, 16, 1, 7, 9, 2, 15, 14],
  [11, 3, 8, 12, 18, 0, 10, 4, 17, 6, 5, 13, 16, 7, 1, 9, 2, 15, 14],
  [11, 8, 18, 12, 3, 4, 10, 0, 2, 14, 5, 13, 17, 6, 16, 1, 7, 9, 15],
  [11, 8, 12, 18, 3, 10, 4, 0, 2, 14, 17, 6, 5, 13, 16, 7, 1, 9, 15]]

def raw (k : Fin 5) (i j : I) := (rows58[k.val]![i.val]!).testBit j.val
def map19 (L : List (List Nat)) (k : Fin 5) (i : I) : I :=
  ⟨L[k.val]![i.val]! % 19,Nat.mod_lt _ (by decide)⟩
theorem reverseMap : ∀ k i, map19 fromBlock k (map19 toBlock k i) = i := by decide +kernel
theorem forwardMap : ∀ k i, map19 toBlock k (map19 fromBlock k i) = i := by decide +kernel
theorem check58 : ∀ k i j, raw k (map19 toBlock k i) (map19 toBlock k j) = X i j := by
  decide +kernel
variable {V : Type} (D : OGraph V)
theorem block58 {U : Finset V} (k : Fin 5) : Copy D U (raw k) ↔ Copy D U X := by
  constructor
  · rintro ⟨f,⟨inj,cov⟩,e⟩
    refine ⟨fun i => f (map19 toBlock k i), ⟨?_,?_⟩, ?_⟩
    · intro i j h
      simpa only [reverseMap] using congrArg (map19 fromBlock k) (inj h)
    · intro x
      rw [cov]
      refine ⟨?_, fun ⟨j,h⟩ => ⟨map19 toBlock k j,h⟩⟩
      rintro ⟨i,rfl⟩
      exact ⟨map19 fromBlock k i,congrArg f (forwardMap k i)⟩
    intro i j
    exact (e _ _).trans (by rw [check58])
  rintro ⟨f,⟨inj,cov⟩,e⟩
  refine ⟨fun i => f (map19 fromBlock k i), ⟨?_,?_⟩, ?_⟩
  · intro i j h
    simpa only [forwardMap] using congrArg (map19 toBlock k) (inj h)
  · intro x
    rw [cov]
    refine ⟨?_,fun ⟨j,h⟩ => ⟨map19 fromBlock k j,h⟩⟩
    rintro ⟨i,rfl⟩
    exact ⟨map19 toBlock k i,congrArg f (reverseMap k i)⟩
  intro i j
  have t := check58 k (map19 fromBlock k i) (map19 fromBlock k j)
  rw [forwardMap,forwardMap] at t
  exact (e _ _).trans (by rw [t])
end K63.Puro.Red31.Core19
#print axioms K63.Puro.Red31.Core19.block58
