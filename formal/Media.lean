/-
  Promediado de la desigualdad de corte sobre todos los vértices.
  Se conservan los grados de los vecinos para hacer el doble recuento.
-/
import Quadratic

namespace K63.Direct
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

theorem any_vertex {U : Finset V} {v : V} {p : ℕ}
    (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p+1))
    (hv : v ∈ U) :
    let X := D.nonIn U v
    let d := D.degIn U v
    2 * D.arcsIn X + 4 * X.card + (2*p + 1) * d +
      ((∑ u ∈ D.outIn U v, D.degIn U u) + (∑ u ∈ D.inIn U v, D.degIn U u)) ≤
      2 * D.arcsIn U + 4 * p * (p+1) := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  have hh (S : Finset V) (hs : S ⊆ U) (hi : D.IsIndep S) (hd : Disjoint S X) :
      2 * X.card + 2 * p * S.card ≤ D.between S X + 2 * p * (p+1) := by
    have hc := hn.card_lt hs hi
    let r := p - S.card
    have hr : S.card + r = p := by unfold r; omega
    have h := wide_cut D ht hi hd
      (hn.mono (Finset.union_subset hs (D.nonIn_subset U v))) (hn.nonIn hv) hr
    have hh := congrArg (fun x : ℕ => 2 * p * x) hr
    linarith only [h,hh]
  have ha := hh A (D.outIn_subset U v) (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
  have hb := hh B (D.inIn_subset U v) (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
  have hea : D.degIn U v = A.card + B.card := D.degIn_eq U v
  obtain ⟨ca,cb⟩ := Puro.cost D hv ht
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ u ∈ B, D.degIn U u) at ca
  change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ u ∈ A, D.degIn U u) at cb
  change 2 * D.arcsIn X + 4 * X.card + (2*p+1) * D.degIn U v +
     ((∑ u ∈ A, D.degIn U u) + (∑ u ∈ B, D.degIn U u)) ≤ _
  rw [hea]
  linarith only [ha,hb,ca,cb]

/-- En el doble recuento, el grado de u aparece una vez por cada vecino de u. -/
theorem sum_neighbour_degrees (U : Finset V) :
    (∑ v ∈ U, ((∑ u ∈ D.outIn U v, D.degIn U u) +
                 (∑ u ∈ D.inIn U v, D.degIn U u))) =
      ∑ v ∈ U, (D.degIn U v)^2 := by
  simp only [outIn,inIn,Finset.sum_filter,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← add_mul,add_comm]
  change ((D.outIn U v).card + (D.inIn U v).card) * D.degIn U v = (D.degIn U v)^2
  rw [← D.degIn_eq,pow_two]

theorem nat_mul_sum (s : Finset V) (f : V → ℕ) (a : ℕ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx,sum_insert hx, Nat.mul_add,ih]

/-- Desigualdad de corte global, sin sustituir el grado por su mínimo. -/
theorem global_ineq (p : ℕ) (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p+1)) :
    2 * (∑ v ∈ U, D.arcsIn (D.nonIn U v)) + 4 * (∑ v ∈ U, (D.nonIn U v).card)
      + (2*p + 1)*(2*D.arcsIn U) + (∑ v ∈ U, (D.degIn U v)^2) ≤
      (2 * D.arcsIn U + 4 * p * (p+1))*U.card := by
  have h := Finset.sum_le_sum (s:=U) fun v hv => any_vertex D ht hn hv
  have hs : (∑ u ∈ U, D.degIn U u) = 2 * D.arcsIn U := D.between_self U
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← nat_mul_sum,← nat_mul_sum,← nat_mul_sum,hs,
      sum_neighbour_degrees D,Finset.sum_const,smul_eq_mul,
      Nat.mul_comm U.card] at h
  exact h

/-- Los no vecinos ordenados completan las incidencias de arcos y la diagonal. -/
theorem sum_nonIn (U : Finset V) :
    (∑ v ∈ U, (D.nonIn U v).card) + 2*D.arcsIn U + U.card = U.card^2 := by
  have h : ∀ v ∈ U, (D.nonIn U v).card + D.degIn U v + 1 = U.card := by
    intro v hv
    have := D.card_eq_of_mem hv
    rw [D.degIn_eq]
    omega
  have hs : (∑ u ∈ U, D.degIn U u) = 2 * D.arcsIn U := D.between_self U
  have eq := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs,
    Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_const,smul_eq_mul,
    ← pow_two] at eq
  exact eq

end K63.Direct

#print axioms K63.Direct.global_ineq
#print axioms K63.Direct.sum_nonIn
