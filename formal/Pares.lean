import Privados

namespace K63.Extra
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

/-- Al sumar un peso sobre todas las clases privadas, cada vértice con
un único contacto en S interviene una sola vez. -/
theorem sum_priv (S X : Finset V) (f : V → ℕ) :
    (∑ s ∈ S, ∑ x ∈ privados D S X s, f x) =
    ∑ x ∈ X, if D.degIn S x = 1 then f x else 0 := by
  simp only [privados, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : D.degIn S x = 1
  · simp only [h, true_and, ite_true]
    rw [← sum_filter]
    change (∑ _s ∈ D.nbIn S x, f x) = f x
    rw [sum_const, show (D.nbIn S x).card = 1 from h, one_smul]
  · simp [h]

/-- Las clases de cero y un contacto corrigen el recuento doble. -/
theorem count_priv (S X : Finset V) :
    2 * X.card ≤ D.between S X + 2 * (blancos D S X).card +
      (∑ s ∈ S, (privados D S X s).card) := by
  have he := sum_priv D S X (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [he]
  have h : X.card • 2 ≤ ∑ x ∈ X,
      (D.degIn S x + 2 * (if D.degIn S x = 0 then 1 else 0) +
        (if D.degIn S x = 1 then 1 else 0)) :=
    card_nsmul_le_sum _ _ _ fun x _ => by split_ifs <;> omega
  rw [smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib] at h
  have hh : (∑ x ∈ X, 2 * (if D.degIn S x = 0 then 1 else 0)) =
      2 * (blancos D S X).card := by
    simp_rw [two_mul]
    rw [sum_add_distrib, ← card_filter]
    rfl
  rw [hh] at h
  exact h

/-- Los contactos privados con los vértices sin contacto y los arcos
entre estos últimos se cargan a los grados de estos en X. -/
theorem cross_priv {p : ℕ} (S X : Finset V) (ht : ¬ D.HasTT) (hx : D.NoIndepIn X p) :
    (∑ s ∈ S, D.between (privados D S X s) (blancos D S X)) +
      2 * D.arcsIn (blancos D S X) + 2 * (blancos D S X).card ≤
    2 * p * (blancos D S X).card := by
  let Z := blancos D S X
  have hs : (∑ s ∈ S, D.between (privados D S X s) Z) + 2 * D.arcsIn Z ≤
      D.between X Z := by
    rw [← D.between_self Z, Puro.symm D X Z]
    simp_rw [Puro.symm D (privados D S X _) Z]
    unfold between
    rw [sum_priv D S X (D.degIn Z)]
    conv_lhs =>
      rhs
      change ∑ x ∈ X.filter (fun y => D.degIn S y = 0), D.degIn Z x
      rw [sum_filter]
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => by split_ifs <;> omega
  have hd : D.between X Z + 2 * Z.card ≤ 2 * p * Z.card := by
    have hu : (∑ z ∈ Z, (D.degIn X z + 2)) ≤ Z.card • (2 * p) := by
      refine sum_le_card_nsmul _ _ _ fun z _ => ?_
      have ho := hx.card_lt (D.outIn_subset X z) (isIndep_outIn ht _ _)
      have hi := hx.card_lt (D.inIn_subset X z) (isIndep_inIn ht _ _)
      rw [D.degIn_eq]
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul,
      mul_comm Z.card 2, mul_comm Z.card (2 * p)] at hu
    exact hu
  exact (Nat.add_le_add_right hs (2 * Z.card)).trans hd

end K63.Extra
