import Perfil148
import Peso147
import Comun30

/-!
En la parte condicional, h9 y h71 son las dos entradas de cálculo externo.
La cota general de doce no las usa.
-/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 2600000
variable {V : Type} (D : OGraph V)

theorem pesoPorArcos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    (if D.arcsIn U ≤ 148 then 21 else if D.arcsIn U = 149 then 15 else 12) ≤
      ∑ v ∈ U, perdida D U v := by
  have := gastoTotal D ht hn hu
  split_ifs
  · by_cases eq : D.arcsIn U = 148
    · exact veintiuno148 D U ht hn hu eq
    exact veintiuno147 D U ht hn hu (by omega)
  · exact quince149 D U ht hn hu (by omega)
  exact doceRegular D U ht hn hu (by omega)

theorem doce65 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    (∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64) ∨
    12 ≤ (U.filter fun v => D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65).card := by
  by_cases h : ∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64
  · exact Or.inl h
  right
  push Not at h
  have p (v : V) (hv : v ∈ U) : perdida D U v =
      (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65 then 1 else 0) := by
    have := h v hv
    unfold perdida
    split_ifs <;> omega
  have k := pesoPorArcos D U ht hn hu
  rw [sum_congr rfl p,← card_filter] at k
  split_ifs at k <;> omega

theorem masa71 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (h9 : ∀ v ∈ U, 9 ≤ D.degIn U v)
    (h71 : ∀ v ∈ U, D.degIn U v = 9 → 71 ≤ D.arcsIn (D.nonIn U v)) :
    let m := (gasto D U U:ℤ)
    120 + 96*m - 4*m^2 ≤
      16*(∑ v ∈ altos D U, (66-(D.arcsIn (D.nonIn U v):ℤ))) := by
  let m := (gasto D U U:ℤ)
  let A := -204-8*m
  let B := 45+4*m
  have tot := gastoTotal D ht hn hu
  have p (v : V) (hv : v ∈ U) :
      cuentaFila D U v ≤ A + 4*comunesM D U v + B*(falta D U v:ℤ) +
        15*(gasto D U (D.nbIn U v):ℤ) +
        16*(if D.degIn U v = 10 then 66-(D.arcsIn (D.nonIn U v):ℤ) else 0) := by
    have d := tope10 D ht hn hv
    by_cases h : D.degIn U v = 10
    · have := diezConSigno D ht hn hu hv h
      rw [ite_eq_left h,show falta D U v = 0 by unfold falta; omega]
      simp only [Nat.cast_zero,mul_zero]
      unfold A m
      omega
    have n : D.degIn U v = 9 := by have := h9 v hv; omega
    have := (nuevePerfilPar D ht hn hu hv n).2
    have := h71 v hv n
    rw [ite_eq_right h,show falta D U v = 1 by unfold falta; omega]
    simp only [Nat.cast_one,mul_one]
    unfold A B m
    omega
  have s := sum_le_sum p
  rw [cuentaFilaTotal] at s
  conv_rhs at s =>
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,hu,zfactorM,zfactorM,zfactorM,zfactorM,← castSumaM,← sum_filter]
  have b := balanceConj D U ht hn hu
  have g : (∑ v ∈ U, falta D U v) = gasto D U U := rfl
  rw [g] at s
  dsimp only [A,B,m] at s
  dsimp only
  norm_num only [Nat.cast_ofNat] at s
  have z : (30:ℤ) ≤ ((altos D U).card:ℤ) + (gasto D U U:ℤ) := by
    have := altosSub D ht hn (Subset.refl U)
    omega
  unfold altos at z b ⊢
  linarith only [s,b,z]

theorem corto148 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (h9 : ∀ v ∈ U, 9 ≤ D.degIn U v)
    (h71 : ∀ v ∈ U, D.degIn U v = 9 → 71 ≤ D.arcsIn (D.nonIn U v))
    (he : D.arcsIn U ≤ 148) :
    ∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64 := by
  by_contra! h
  have p (v : V) (hv : v ∈ altos D U) :
      66-(D.arcsIn (D.nonIn U v):ℤ) ≤ 1 := by
    obtain ⟨vu,d⟩ := mem_filter.mp hv
    have := h v vu d
    omega
  have s := sum_le_sum p
  rw [sum_const,nsmul_eq_mul,mul_one] at s
  have k (v : V) (hv : v ∈ U) :
      (if D.degIn U v = 10 then 1 else 0) + falta D U v = 1 := by
    have := h9 v hv
    have := tope10 D ht hn hv
    unfold falta
    split_ifs <;> omega
  have t := sum_congr rfl k
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one,hu] at t
  change (altos D U).card + gasto D U U = 30 at t
  have tot := gastoTotal D ht hn hu
  have small := Rigidez.e30 D U ht hn hu
  have b := masa71 D U ht hn hu h9 h71
  dsimp only at b
  have l : 0 ≤ (gasto D U U:ℤ) - 4 := by omega
  have u : 0 ≤ 24 - (gasto D U U:ℤ) := by omega
  have tt : ((altos D U).card:ℤ) + (gasto D U U:ℤ) = 30 := by omega
  linarith only [mul_nonneg l u,tt,s,b]

end K63.Puro.Red31
#print axioms K63.Puro.Red31.pesoPorArcos
#print axioms K63.Puro.Red31.doce65
#print axioms K63.Puro.Red31.masa71
#print axioms K63.Puro.Red31.corto148
