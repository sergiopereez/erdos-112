import Cyclic19
import Mathlib.Data.Finset.Sort

/-! Positive controls for the sparse order-19 models. -/
namespace K63.Puro.Red31.Core19
open Finset OGraph
set_option maxHeartbeats 65000000
set_option maxRecDepth 8192
def os (b : Bool) (i j : I) := if b then X i j else R i j
theorem asymmetric : ∀ b i j, os b i j = true → os b j i = false := by decide +kernel
def sample (b : Bool) : OGraph I where
  arc i j := os b i j = true
  asymm i j z := Bool.eq_false_iff.mp (asymmetric b i j z)

theorem sampleTT (b : Bool) : ¬ (sample b).HasTT := by
  have t : ∀ c i j k, os c i j = true → os c j k = true → os c i k = false := by
    decide +kernel
  rintro ⟨i,j,k,h,g,z⟩
  exact Bool.eq_false_iff.mp (t b i j k h g) z

def hit (i j : I) := R i j || R j i

theorem hits : ∀ i j : I, i < j → hit i j = false →
    ∀ k : I, j < k → hit i k = false → hit j k = false →
    ∀ m : I, k < m → hit i m = false → hit j m = false → hit k m = false →
    ∀ n : I, m < n → hit i n = false → hit j n = false →
    hit k n = false → hit m n = false → False := by decide +kernel

theorem sampleFree (b : Bool) : (sample b).NoIndepIn univ 5 := by
  intro S _ hs hi
  let f := S.orderEmbOfFin hs
  have h (x y : Fin 5) : hit (f x) (f y) = false := by
    have a (k l : Fin 5) : R (f k) (f l) = false := by
      apply Bool.eq_false_iff.mpr
      intro hk
      apply hi _ (S.orderEmbOfFin_mem hs k) _ (S.orderEmbOfFin_mem hs l)
      change os b (f k) (f l) = true
      cases b <;> simp [os, X, hk]
    simp [hit,a]
  exact hits _ _ (f.strictMono (show (0 : Fin 5) < 1 by decide)) (h _ _)
    _ (f.strictMono (show (1 : Fin 5) < 2 by decide)) (h _ _) (h _ _)
    _ (f.strictMono (show (2 : Fin 5) < 3 by decide)) (h _ _) (h _ _) (h _ _)
    _ (f.strictMono (show (3 : Fin 5) < 4 by decide)) (h _ _) (h _ _) (h _ _) (h _ _)

theorem sampleSize (b : Bool) :
    (sample b).arcsIn univ = if b then 58 else 57 := by
  have d : ∀ c : Bool, (∑ i : I, ((univ : Finset I).filter fun j =>
             os c i j = true).card) = if c then 58 else 57 := by decide +kernel
  rw [← sum_card_outIn, ← d b]
  refine sum_congr rfl fun i _ => congrArg card ?_
  ext j
  simp only [mem_outIn, mem_filter]
  rfl

theorem examples (b : Bool) :
    ¬ (sample b).HasTT ∧ (sample b).NoIndepIn univ 5 ∧
       (sample b).arcsIn univ = if b then 58 else 57 :=
  ⟨sampleTT b, sampleFree b, sampleSize b⟩
end K63.Puro.Red31.Core19
#print axioms K63.Puro.Red31.Core19.examples
#check K63.Puro.Red31.Core19.examples
