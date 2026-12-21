import Diecinueve
import Privados

namespace K63.Puro.Red31.Piso
open Finset OGraph K63.Extra Diecinueve
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

theorem trio {U S X : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (su : S ⊆ U) (xu : X ⊆ U) (hd : Disjoint S X) (hi : D.IsIndep S)
    (hs : S.card = 3) : X.card ≤ D.between S X + 3 := by
  have n : D.NoIndepIn (blancos D S X) 2 :=
    libreZ D hi hd (hn.mono (union_subset su xu)) (r:=1) (by omega)
  have := n.card_lt_of_forces ht forces_2_4
  have b (x : V) (_ : x ∈ X) :
      1 ≤ D.degIn S x + if D.degIn S x = 0 then 1 else 0 := by split_ifs <;> omega
  have k := sum_le_sum b
  rw [sum_add_distrib,←card_filter,sum_const,smul_eq_mul,mul_one] at k
  change X.card ≤ D.between S X + (blancos D S X).card at k
  omega

theorem cinco {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U = 57) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 5) :
    let A := D.outIn U v
    let B := D.inIn U v
    let X := D.nonIn U v
    33 ≤ D.arcsIn X ∧ D.arcsIn X ≤ 34 ∧
    ((A.card=3 ∧ B.card=2 ∧ 10 ≤ D.between A X ∧ D.between A X ≤ 11) ∨
     (B.card=3 ∧ A.card=2 ∧ 10 ≤ D.between B X ∧ D.between B X ≤ 11)) := by
  have cx : (D.nonIn U v).card=13 := by have := unionDegree D U hv; omega
  have dx := density13 D _ ht (hn.nonIn hv) cx
  have xa := D.outIn_subset U v
  have xb := D.inIn_subset U v
  have xx := D.nonIn_subset U v
  obtain ⟨_,a3,a4⟩ := lado D ht hn xa xx (D.disjoint_outIn_nonIn U v)
    (isIndep_outIn ht U v) (hn.nonIn hv)
  obtain ⟨_,b3,b4⟩ := lado D ht hn xb xx (D.disjoint_inIn_nonIn U v)
    (isIndep_inIn ht U v) (hn.nonIn hv)
  have b (x : V) (m : x ∈ U) := (cotas D ht hn hu (le_of_eq he) m).1
  have la := card_nsmul_le_sum (D.outIn U v) (fun x => D.degIn U x) 5 (fun x hx => b x (xa hx))
  have lb := card_nsmul_le_sum (D.inIn U v) (fun x => D.degIn U x) 5 (fun x hx => b x (xb hx))
  rw [smul_eq_mul] at la lb
  obtain ⟨ca,cb⟩ := cost D hv ht
  obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
  rw [D.degIn_eq] at dv
  dsimp only
  omega

theorem seis {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U = 57)
    (reg : ∀ x ∈ U, D.degIn U x = 6) {v : V} (hv : v ∈ U) :
    (D.outIn U v).card = 3 ∧ (D.inIn U v).card = 3 ∧
    26 ≤ D.arcsIn (D.nonIn U v) ∧ D.arcsIn (D.nonIn U v) ≤ 27 := by
  have dv := reg v hv
  have cx : (D.nonIn U v).card=12 := by have := unionDegree D U hv; omega
  have dx := mejora12 D _ ht (hn.nonIn hv) cx
  have xa := D.outIn_subset U v
  have xb := D.inIn_subset U v
  have xx := D.nonIn_subset U v
  have a3 := trio D ht hn xa xx (D.disjoint_outIn_nonIn U v) (isIndep_outIn ht U v)
  have a4 := (lado D ht hn xa xx (D.disjoint_outIn_nonIn U v)
    (isIndep_outIn ht U v) (hn.nonIn hv)).2.2
  have b4 := (lado D ht hn xb xx (D.disjoint_inIn_nonIn U v)
    (isIndep_inIn ht U v) (hn.nonIn hv)).2.2
  have la := card_nsmul_le_sum (D.outIn U v) (fun x => D.degIn U x) 6 (fun x hx => (reg x (xa hx)).ge)
  have lb := card_nsmul_le_sum (D.inIn U v) (fun x => D.degIn U x) 6 (fun x hx => (reg x (xb hx)).ge)
  rw [smul_eq_mul] at la lb
  obtain ⟨ca,cb⟩ := cost D hv ht
  obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
  rw [D.degIn_eq] at dv
  omega

theorem casos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U = 57) :
    (∃ v ∈ U, D.degIn U v = 5) ∨
    ((∀ v ∈ U, D.degIn U v = 6) ∧ ((∃ v ∈ U, D.arcsIn (D.nonIn U v) = 26) ∨
      ∀ v ∈ U, D.arcsIn (D.nonIn U v) = 27)) := by
  by_cases h : ∃ v ∈ U, D.degIn U v = 5
  · exact Or.inl h
  have min6 (v : V) (hv : v ∈ U) : 6 ≤ D.degIn U v := by
    have := (cotas D ht hn hu he.le hv).1
    have hne : D.degIn U v ≠ 5 := fun e => h ⟨v,hv,e⟩
    omega
  have reg (v : V) (hv : v ∈ U) : D.degIn U v = 6 := by
    have k := card_nsmul_le_sum (U.erase v) (fun x => D.degIn U x) 6
      (fun x hx => min6 x (mem_of_mem_erase hx))
    rw [smul_eq_mul,card_erase_of_mem hv,hu] at k
    have hand : ∑ x ∈ U, D.degIn U x = 2*D.arcsIn U := D.between_self _
    rw [←add_sum_erase U _ hv] at hand
    have := min6 v hv
    omega
  refine Or.inr ⟨reg,?_⟩
  by_cases e : ∃ v ∈ U, D.arcsIn (D.nonIn U v) = 26
  · exact Or.inl e
  right
  intro v hv
  have k := (seis D ht hn hu he reg hv).2.2
  have hne : D.arcsIn (D.nonIn U v) ≠ 26 := fun r => e ⟨v,hv,r⟩
  omega

end K63.Puro.Red31.Piso
#print axioms K63.Puro.Red31.Piso.cinco
#print axioms K63.Puro.Red31.Piso.seis
#print axioms K63.Puro.Red31.Piso.casos
