/-
  Paso de inducción para la cota n(n−1) del problema de Erdős y Rado.
  Adaptación de la proposición de inducción de Orden (Zenodo 25437083).
-/
import K63.Small

namespace K63

open Finset OGraph
open scoped Classical

/-- La cota cuadrática en dos órdenes consecutivos implica la del siguiente. -/
theorem step_lower (n : ℕ) (hn : 7 ≤ n)
    (ha : Forces n (n * (n - 1))) (hb : Forces (n + 1) ((n + 1) * n)) :
    Forces (n + 2) ((n + 2) * (n + 1)) := by
  refine forces_of_false fun D hTT hno => ?_
  have hsize : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
  -- La cota para n+1 obliga a que ambos semigrados sean máximos.
  have hreg : ∀ u : Fin ((n + 2) * (n + 1)),
      (D.outIn univ u).card = n + 1 ∧ (D.inIn univ u).card = n + 1 ∧
      (D.nonIn univ u).card + 1 = (n + 1) * n := by
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno hb (mem_univ u)
    simp only [card_univ, Fintype.card_fin] at h4
    omega
  let v : Fin ((n + 2) * (n + 1)) := ⟨0, by omega⟩
  obtain ⟨ho, hi, hI⟩ := hreg v
  have key := sum_degIn_nonIn_ge hTT hno ho hi
  have hdeg : ∀ y ∈ D.nonIn univ v, D.degIn univ y = 2 * (n + 1) := by
    intro y _
    obtain ⟨a, b, -⟩ := hreg y
    rw [D.degIn_eq, a, b]
    omega
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul] at key
  -- En el conjunto de no vecinos la cota para n obliga a grado al menos 2n−1.
  have hnoI : D.NoIndepIn (D.nonIn univ v) (n + 1) := hno.nonIn (mem_univ v)
  have heq : (n + 1) * n = n * (n - 1) + 2 * n := by
    have e := congrArg (fun t : ℕ => n * t) (show n - 1 + 1 = n by omega)
    simp only [Nat.mul_add, Nat.mul_one] at e
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have lo : (D.nonIn univ v).card • (2 * n - 1) ≤
      D.between (D.nonIn univ v) (D.nonIn univ v) :=
    card_nsmul_le_sum _ _ _ fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hnoI ha hy
      rw [D.degIn_eq]
      omega
  rw [smul_eq_mul] at lo
  -- La diferencia de grados es tres, mientras el corte exige más de 3|I|.
  have diff : 2 * (n + 1) = (2 * n - 1) + 3 := by omega
  rw [diff, Nat.mul_add _ (2 * n - 1) 3, Nat.mul_comm _ 3] at key
  have small : (D.nonIn univ v).card ≤ 4 * (n + 1) := by omega
  have big := Nat.mul_le_mul_left (n + 1) hn
  rw [Nat.mul_comm _ 7] at big
  omega

end K63

#print axioms K63.step_lower
