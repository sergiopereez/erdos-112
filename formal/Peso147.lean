import Nueve30

/-!
Si hay a lo sumo 147 arcos, el peso sobre los vértices de grado diez es
al menos 21. Solo se usa el suelo formal de 138 arcos para el extremo inferior.
-/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000
variable {V : Type} (D : OGraph V)

theorem veintiuno147 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (e : D.arcsIn U ≤ 147) :
    21 ≤ ∑ v ∈ U, perdida D U v := by
  let H := altos D U
  have sub : H ⊆ U := filter_subset _ _
  have small := Rigidez.e30 D U ht hn hu
  have g := gastoTotal D ht hn hu
  have hs : U.card ≤ H.card + gasto D U U := altosSub D ht hn (Subset.refl U)
  have atH (v : V) (hv : v ∈ H) :
      gasto D U U ≤ 2*perdida D U v + 2 + gasto D U (D.nbIn U v) ∧
      18 ≤ H.card + 2*perdida D U v := by
    have d : D.degIn U v = 10 := (mem_filter.mp hv).2
    have hx := gastoAlto D ht hn hu (sub hv) d
    have := gastoPartes D (sub hv)
    have z : falta D U v = 0 := by unfold falta; omega
    let W := insert v (D.nonIn U v)
    have hW : W ⊆ U := insert_subset (sub hv) (D.nonIn_subset _ _)
    have vv : v ∉ D.nonIn U v := fun h => (mem_nonIn.mp h).2.1 rfl
    have h : W.card ≤ H.card + gasto D U W := altosSub D ht hn hW
    unfold W gasto at h
    rw [card_insert_of_notMem vv,sum_insert vv] at h
    change _ ≤ H.card + (falta D U v + gasto D U (D.nonIn U v)) at h
    rw [perdida,ite_eq_left d]
    omega
  have sp : (∑ v ∈ H, perdida D U v) ≤ ∑ v ∈ U, perdida D U v :=
    sum_le_sum_of_subset sub
  have low (s : ℕ) (u : H.card + 2*s ≤ 19) : H.card*s ≤ ∑ v ∈ U, perdida D U v := by
    have h (v : V) (hv : v ∈ H) : s ≤ perdida D U v := by have := atH v hv; omega
    have ss := sum_le_sum h
    rw [sum_const,smul_eq_mul] at ss
    exact ss.trans sp
  by_cases L : H.card ≤ 10
  · have := low 4 (by omega)
    omega
  by_cases M : H.card ≤ 15
  · have := low 2 (by omega)
    omega
  have upper := sum_le_sum (fun v hv => (atH v hv).1)
  have sum2 (S : Finset V) : (∑ v ∈ S, 2 * perdida D U v) = 2 * ∑ v ∈ S, perdida D U v := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih => rw [sum_insert hx,sum_insert hx, Nat.mul_add,ih]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,sum2] at upper
  have n : (∑ v ∈ H, gasto D U (D.nbIn U v)) ≤ 9 * gasto D U U :=
    (sum_le_sum_of_subset sub).trans (gastoVecinos D U)
  have key (s : ℕ) (le : s ≤ H.card) : s*(gasto D U U - 2) ≤ 2*(∑ v ∈ U, perdida D U v) + 9*gasto D U U := by
    have h := Nat.mul_le_mul_right (gasto D U U - 2) le
    conv_rhs at h => rw [Nat.mul_sub]
    omega
  by_cases h : H.card ≥ 24
  · have := key 24 h
    omega
  by_cases h2 : H.card ≥ 22
  · have := key 22 h2
    omega
  by_cases h3 : H.card ≥ 20
  · have := key 20 h3
    omega
  by_cases h4 : H.card ≥ 18
  · have := key 18 h4
    omega
  have := key 16 (by omega)
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.veintiuno147
