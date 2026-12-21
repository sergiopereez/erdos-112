import Defecto30

/-!
Si el defecto total es al menos cuatro, hay muchos vértices de grado
diez con pocos arcos en el núcleo. El argumento es un doble recuento.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

noncomputable def cortos (U : Finset V) (k : ℕ) : Finset V :=
  U.filter fun v => D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ k

/-- El número de altos que superan k arcos en su núcleo está acotado
por los defectos que esos vértices deben ver entre sus vecinos. -/
theorem cuentaCortos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {k r : ℕ} (kr : 2*k + r = 132)
    (lt : (cortos D U k).card < (altos D U).card) :
    20 ≤ (altos D U).card + r ∧
    ((altos D U).card - (cortos D U k).card) * (gasto D U U - r) ≤ 9 * gasto D U U := by
  let G := altos D U \ cortos D U k
  have sub : cortos D U k ⊆ altos D U := by
    intro v hv
    obtain ⟨h,d,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,d⟩
  have gt := card_sdiff_add_card_eq_card sub
  have gh : G ⊆ altos D U := sdiff_subset
  have gu : G ⊆ U := gh.trans (filter_subset _ _)
  have size : G.card = (altos D U).card - (cortos D U k).card := by unfold G; omega
  have point (v : V) (hv : v ∈ G) :
      falta D U v = 0 ∧ (D.nonIn U v).card = 19 ∧ gasto D U (D.nonIn U v) ≤ r := by
    have d : D.degIn U v = 10 := (mem_filter.mp (gh hv)).2
    have hi : k < D.arcsIn (D.nonIn U v) := by
      by_contra! h
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨gu hv,d,h⟩)
    obtain ⟨hx,_,_,_⟩ := gastoAlto D ht hn hu (gu hv) d
    exact ⟨by unfold falta; omega,hx,by omega⟩
  constructor
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
    obtain ⟨z,hx,le⟩ := point v hv
    have ne : v ∉ D.nonIn U v := fun h => (mem_nonIn.mp h).2.1 rfl
    have s := altosSub D ht hn (insert_subset (gu hv) (D.nonIn_subset U v))
    rw [card_insert_of_notMem ne,hx,gasto,sum_insert ne,z] at s
    unfold gasto at le
    omega
  · have see (v : V) (hv : v ∈ G) : gasto D U U - r ≤ gasto D U (D.nbIn U v) := by
      obtain ⟨_,_,_⟩ := point v hv
      have := gastoPartes D (gu hv)
      omega
    have cap : (∑ v ∈ G, gasto D U (D.nbIn U v)) ≤ 9 * gasto D U U :=
      (sum_le_sum_of_subset gu).trans (gastoVecinos D U)
    have sum := sum_le_sum see
    rw [sum_const,smul_eq_mul,size] at sum
    exact sum.trans cap

private theorem empuje {a b m r : ℕ} (bound : a * (m-r) ≤ 9*m) (le : b ≤ a) :
    b*(m-r) ≤ 9*m := (Nat.mul_le_mul_right _ le).trans bound

theorem muchos65 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U ≤ 148) :
    6 ≤ (cortos D U 65).card ∧ (139 ≤ D.arcsIn U → 8 ≤ (cortos D U 65).card) := by
  have h := altosSub D ht hn (Subset.refl U)
  rw [hu] at h
  have g := gastoTotal D ht hn hu
  have e := Rigidez.e30 D U ht hn hu
  by_cases lt : (cortos D U 65).card < (altos D U).card
  · obtain ⟨h1,b⟩ := cuentaCortos D U ht hn hu (r:=2) (by decide) lt
    have high : 8 ≤ (cortos D U 65).card := by
      by_contra! q
      have := empuje b (b:=11) (by omega)
      have := empuje b (b:=12) (by omega)
      have := empuje b (b:=15) (by omega)
      have := empuje b (b:=18) (by omega)
      have := empuje b (b:=19) (by omega)
      omega
    omega
  · omega

theorem muchos64 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U ≤ 146) :
    4 ≤ (cortos D U 64).card := by
  have h := altosSub D ht hn (Subset.refl U)
  rw [hu] at h
  have g := gastoTotal D ht hn hu
  have e := Rigidez.e30 D U ht hn hu
  by_contra! q
  obtain ⟨h1,b⟩ := cuentaCortos D U ht hn hu (k:=64) (r:=4) (by decide) (by omega)
  have := empuje b (b:=13) (by omega)
  have := empuje b (b:=14) (by omega)
  have := empuje b (b:=16) (by omega)
  have := empuje b (b:=18) (by omega)
  have := empuje b (b:=19) (by omega)
  omega

theorem alguno63 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U ≤ 141) :
    1 ≤ (cortos D U 63).card := by
  have h := altosSub D ht hn (Subset.refl U)
  rw [hu] at h
  have g := gastoTotal D ht hn hu
  have e := Rigidez.e30 D U ht hn hu
  by_contra! q
  obtain ⟨h1,b⟩ := cuentaCortos D U ht hn hu (k:=63) (r:=6) (by decide) (by omega)
  have := empuje b (b:=14) (by omega)
  omega

end K63.Puro.Red31

#print axioms K63.Puro.Red31.muchos65
#print axioms K63.Puro.Red31.muchos64
#print axioms K63.Puro.Red31.alguno63
