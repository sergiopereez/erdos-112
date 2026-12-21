import Afinar30

/-!
En orden 30 con 149 arcos, cada dirección tiene un único semigrado de
cuatro y los otros veintinueve valen cinco. La suma de los números de
vecinos comunes, en ambas direcciones y sobre pares ordenados, es 1482.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

noncomputable def comunesM (U : Finset V) (v : V) : ℤ :=
  (∑ w ∈ U, sal D U v w) + ∑ w ∈ U, ent D U v w

private theorem cuadradoPermuta (U : Finset V) (f : V → V → ℤ) :
    (∑ v ∈ U, ∑ w ∈ U, ∑ z ∈ U, f v z * f w z) =
    (∑ z ∈ U, (∑ v ∈ U, f v z)^2) := by
  have swap (v : V) (_ : v ∈ U) :
      (∑ w ∈ U, ∑ z ∈ U, f v z * f w z) = ∑ z ∈ U, ∑ w ∈ U, f v z * f w z := sum_comm
  rw [sum_congr rfl swap,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have step (v : V) (_ : v ∈ U) :
      (∑ w ∈ U, f v z * f w z) = (∑ w ∈ U, f w z) * f v z := by
    rw [zfactorM,mul_comm]
  rw [sum_congr rfl step,zfactorM,pow_two]

private theorem semigrados (U : Finset V) (hu : U.card = 30) (f : V → ℕ)
    (cap : ∀ v ∈ U, f v ≤ 5) (tot : (∑ v ∈ U, f v) = 149) :
    (∑ v ∈ U, (f v:ℤ)^2) = 741 := by
  have eq (v : V) (hv : v ∈ U) : (f v : ℤ)^2 = 9*(f v : ℤ) - 20 := by
    have low := sum_le_card_nsmul (U.erase v) f 5
      (fun w h => cap w (mem_of_mem_erase h))
    rw [card_erase_of_mem hv,hu,smul_eq_mul] at low
    rw [← sum_erase_add U f hv] at tot
    have := cap v hv
    change (U.erase v).sum f + f v = 149 at tot
    have h : f v = 4 ∨ f v = 5 := by omega
    rcases h with h|h <;> rw [h] <;> rfl
  rw [sum_congr rfl eq,sum_sub_distrib,zfactorM,← castSumaM,tot,sum_const,nsmul_eq_mul,hu]
  rfl

theorem comunes149 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 149) :
    (∑ v ∈ U, comunesM D U v) = 1482 := by
  have card (S : Finset V) : (S.card:ℤ) = ∑ _x ∈ S, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have entrada (v : V) : (∑ w ∈ U, matriz D w v) = ((D.inIn U v).card:ℤ) := by
    rw [card,inIn,sum_filter]
    rfl
  have salida (v : V) : (∑ w ∈ U, matriz D v w) = ((D.outIn U v).card:ℤ) := by
    rw [card,outIn,sum_filter]
    rfl
  have ci := semigrados U hu (fun v => (D.inIn U v).card)
    (fun v hv => (local_bounds ht hn forces_5_23 hv).2.1) ((D.sum_card_inIn U).trans he)
  have co := semigrados U hu (fun v => (D.outIn U v).card)
    (fun v hv => (local_bounds ht hn forces_5_23 hv).1) ((D.sum_card_outIn U).trans he)
  simp only [comunesM,sal_eq,ent_eq,sum_add_distrib]
  rw [cuadradoPermuta U (matriz D),cuadradoPermuta U (fun v w => matriz D w v)]
  simp_rw [entrada,salida]
  rw [ci,co]
  rfl

end K63.Puro.Red31

#print axioms K63.Puro.Red31.comunes149
