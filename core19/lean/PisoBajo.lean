import Minimos
namespace K63.Puro.Red31.Piso
open Finset OGraph K63.Extra Diecinueve
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

def parLados (U : Finset V) (x : V) (a b : ℕ) : Prop :=
  ((D.outIn U x).card = a ∧ (D.inIn U x).card = b) ∨
  ((D.inIn U x).card = a ∧ (D.outIn U x).card = b)

theorem minimoCuatro {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U ≤ 59) (v : V) (hv : v ∈ U) :
    4 ≤ D.degIn U v ∧ D.degIn U v ≤ 8 ∧
    (D.degIn U v = 4 → parLados D U v 2 2) := by
  have xa := D.outIn_subset U v
  have xb := D.inIn_subset U v
  have xx := D.nonIn_subset U v
  have lo (x : V) (hx : x ∈ U) : 4 ≤ D.degIn U x := by
    have := unionDegree D U hx
    have := (hn.nonIn hx).card_lt_of_forces ht forces_4_15
    omega
  have dv := D.degIn_eq U v
  obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
  refine ⟨lo _ hv,by omega,?_⟩
  intro d
  have cx : (D.nonIn U v).card=14 := by have := unionDegree D U hv; omega
  have dx := mejora14 D _ ht (hn.nonIn hv) cx
  have a3 := trio D ht hn xa xx (D.disjoint_outIn_nonIn U v) (isIndep_outIn ht U v)
  have b3 := trio D ht hn xb xx (D.disjoint_inIn_nonIn U v) (isIndep_inIn ht U v)
  have a4 := (lado D ht hn xa xx (D.disjoint_outIn_nonIn U v)
    (isIndep_outIn ht U v) (hn.nonIn hv)).2.2
  have b4 := (lado D ht hn xb xx (D.disjoint_inIn_nonIn U v)
    (isIndep_inIn ht U v) (hn.nonIn hv)).2.2
  have la := card_nsmul_le_sum (D.outIn U v) (fun x => D.degIn U x) 4 (fun x hx => lo x (xa hx))
  have lb := card_nsmul_le_sum (D.inIn U v) (fun x => D.degIn U x) 4 (fun x hx => lo x (xb hx))
  rw [smul_eq_mul] at la lb
  obtain ⟨ca,cb⟩ := cost D hv ht
  unfold parLados
  omega

theorem minimoCinco {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U ≤ 59)
    (lo : ∀ x ∈ U, 5 ≤ D.degIn U x) {v : V} (hv : v ∈ U) (d : D.degIn U v = 5) :
    parLados D U v 3 2 ∧ D.arcsIn (D.nonIn U v) + 23 ≤ D.arcsIn U ∧
    ((D.outIn U v).card = 3 → D.between (D.outIn U v) (D.nonIn U v) + 46 ≤ D.arcsIn U) ∧
    ((D.inIn U v).card = 3 → D.between (D.inIn U v) (D.nonIn U v) + 46 ≤ D.arcsIn U) := by
  have xa := D.outIn_subset U v
  have xb := D.inIn_subset U v
  have xx := D.nonIn_subset U v
  have dv := D.degIn_eq U v
  obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
  have cx : (D.nonIn U v).card=13 := by have := unionDegree D U hv; omega
  have dx := density13 D _ ht (hn.nonIn hv) cx
  obtain ⟨_,a3,a4⟩ := lado D ht hn xa xx (D.disjoint_outIn_nonIn U v)
    (isIndep_outIn ht U v) (hn.nonIn hv)
  obtain ⟨_,b3,b4⟩ := lado D ht hn xb xx (D.disjoint_inIn_nonIn U v)
    (isIndep_inIn ht U v) (hn.nonIn hv)
  have la := card_nsmul_le_sum (D.outIn U v) (fun x => D.degIn U x) 5 (fun x hx => lo x (xa hx))
  have lb := card_nsmul_le_sum (D.inIn U v) (fun x => D.degIn U x) 5 (fun x hx => lo x (xb hx))
  rw [smul_eq_mul] at la lb
  obtain ⟨ca,cb⟩ := cost D hv ht
  unfold parLados
  omega

theorem cuatroCasos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (h58 : 58 ≤ D.arcsIn U) (he : D.arcsIn U ≤ 59) :
    (∃ x ∈ U, parLados D U x 2 2) ∨
    ((∀ x ∈ U, 5 ≤ D.degIn U x) ∧ ∃ x ∈ U, parLados D U x 3 2) ∨
    ((∀ x ∈ U, 6 ≤ D.degIn U x) ∧
      ((∃ x ∈ U, parLados D U x 4 4) ∨
       ((∀ x ∈ U, D.degIn U x ≤ 7) ∧ ∃ x ∈ U, parLados D U x 4 3))) := by
  have b := minimoCuatro D ht hn hu he
  by_cases h4 : ∃ v ∈ U, D.degIn U v=4
  · obtain ⟨v,hv,d⟩ := h4
    exact Or.inl ⟨v,hv,(b v hv).2.2 d⟩
  have l5 (v : V) (hv : v ∈ U) : 5 ≤ D.degIn U v := by
    have := (b v hv).1
    have hne : D.degIn U v ≠ 4 := fun e => h4 ⟨v,hv,e⟩
    omega
  right
  by_cases h5 : ∃ v ∈ U, D.degIn U v=5
  · obtain ⟨v,hv,d⟩ := h5
    exact Or.inl ⟨l5,v,hv,(minimoCinco D ht hn hu he l5 hv d).1⟩
  have l6 (v : V) (hv : v ∈ U) : 6 ≤ D.degIn U v := by
    have := l5 v hv
    have hne : D.degIn U v ≠ 5 := fun e => h5 ⟨v,hv,e⟩
    omega
  refine Or.inr ⟨l6,?_⟩
  by_cases h8 : ∃ v ∈ U, D.degIn U v=8
  · obtain ⟨v,hv,d⟩ := h8
    obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
    have := D.degIn_eq U v
    exact Or.inl ⟨v,hv,by unfold parLados; omega⟩
  have hi (v : V) (hv : v ∈ U) : D.degIn U v ≤ 7 := by
    have := (b v hv).2.1
    have hne : D.degIn U v ≠ 8 := fun e => h8 ⟨v,hv,e⟩
    omega
  refine Or.inr ⟨hi,?_⟩
  by_contra! h
  have l (v : V) (hv : v ∈ U) : D.degIn U v ≤ 6 := by
    obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
    have := D.degIn_eq U v
    have p := h v hv
    have := hi v hv
    unfold parLados at p
    omega
  have k := sum_le_sum l
  have hand : ∑ x ∈ U, D.degIn U x = 2*D.arcsIn U := D.between_self _
  rw [sum_const,smul_eq_mul,hu,hand] at k
  omega
end K63.Puro.Red31.Piso
#print axioms K63.Puro.Red31.Piso.cuatroCasos
#print axioms K63.Puro.Red31.Piso.minimoCinco
