import Regular30

/-!
En orden 30, escribimos la suma de los defectos respecto al grado diez.
Los vértices altos tienen grado diez. Los demás grados pueden ser menores que nueve.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

noncomputable def falta (U : Finset V) (x : V) : ℕ := 10 - D.degIn U x

noncomputable def gasto (U S : Finset V) : ℕ := ∑ x ∈ S, falta D U x

noncomputable def altos (U : Finset V) : Finset V :=
  U.filter fun x => D.degIn U x = 10

theorem tope10 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    {x : V} (hx : x ∈ U) : D.degIn U x ≤ 10 := by
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
  rw [D.degIn_eq]
  omega

theorem gastoEq {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (S : Finset V) (su : S ⊆ U) :
    (∑ x ∈ S, D.degIn U x) + gasto D U S = S.card * 10 := by
  have point (x : V) (hx : x ∈ S) : D.degIn U x + falta D U x = 10 :=
    Nat.add_sub_of_le (tope10 D ht hn (su hx))
  have s := sum_congr rfl point
  rwa [sum_add_distrib,sum_const,smul_eq_mul] at s

theorem gastoTotal {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) : 2*D.arcsIn U + gasto D U U = 300 := by
  have h := gastoEq D ht hn U (Subset.refl _)
  change D.between U U + gasto D U U = _ at h
  rwa [D.between_self,hu] at h

theorem gastoSub {S U : Finset V} (su : S ⊆ U) : gasto D U S ≤ gasto D U U :=
  sum_le_sum_of_subset su

theorem gastoVecinos (U : Finset V) :
    (∑ v ∈ U, gasto D U (D.nbIn U v)) ≤ 9 * gasto D U U := by
  have c (x : V) (_ : x ∈ U) :
      (∑ v ∈ U, if D.Adj x v then falta D U x else 0) ≤ 9*falta D U x := by
    have e : U.filter (fun v => D.Adj x v) = D.nbIn U x := by
      ext v
      simp only [mem_filter,mem_nbIn,D.adj_comm x v]
    rw [← sum_filter,e,sum_const,smul_eq_mul]
    change D.degIn U x * falta D U x ≤ _
    by_cases h : D.degIn U x ≤ 9
    · exact Nat.mul_le_mul_right _ h
    · have z : falta D U x = 0 := by unfold falta; omega
      simp [z]
  unfold gasto nbIn
  simp only [sum_filter]
  rw [sum_comm]
  have sum := sum_le_sum c
  have factor (S : Finset V) : (∑ x ∈ S, 9 * falta D U x) = 9 * ∑ x ∈ S, falta D U x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih => rw [sum_insert hx,sum_insert hx, Nat.mul_add,ih]
  rw [factor] at sum
  exact sum

theorem altosSub {U S : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) (su : S ⊆ U) :
    S.card ≤ (altos D U).card + gasto D U S := by
  have point (x : V) (hx : x ∈ S) :
      1 ≤ (if x ∈ altos D U then 1 else 0) + falta D U x := by
    have := tope10 D ht hn (su hx)
    simp only [altos,mem_filter,su hx,true_and,falta]
    split_ifs <;> omega
  have h := sum_le_sum point
  have sub : S.filter (fun x => x ∈ altos D U) ⊆ altos D U := fun _ h => (mem_filter.mp h).2
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at h
  exact h.trans (Nat.add_le_add_right (card_le_card sub) _)

theorem gastoPartes {U : Finset V} {v : V} (hv : v ∈ U) :
    gasto D U U = falta D U v + gasto D U (D.nbIn U v) + gasto D U (D.nonIn U v) := by
  unfold gasto
  conv_rhs =>
    lhs; lhs
    rw [← sum_singleton (falta D U) v,← show U.filter (fun x => x = v) = {v} by
      rw [filter_eq' U v];simp [hv]]
  simp only [nbIn,nonIn,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases eq : w = v
  · subst w; simp [D.not_adj_self]
  · by_cases edge : D.Adj w v <;> simp [eq,edge]

theorem gastoAlto {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 10) :
    let X := D.nonIn U v
    X.card = 19 ∧
    28 ≤ D.between (D.outIn U v) X ∧ 28 ≤ D.between (D.inIn U v) X ∧
    D.between (D.outIn U v) X + D.between (D.inIn U v) X +
      2*D.arcsIn X + gasto D U X = 190 := by
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  have := D.degIn_eq U v
  have a := lemma2_out ht hn (U:=U) (v:=v) (by omega)
  have b := lemma2_in ht hn (U:=U) (v:=v) (by omega)
  have e := gastoEq D ht hn _ (D.nonIn_subset U v)
  rw [D.sum_degIn_nonIn,D.between_self] at e
  exact ⟨by omega,by omega,by omega,by omega⟩

end K63.Puro.Red31

#print axioms K63.Puro.Red31.gastoAlto
