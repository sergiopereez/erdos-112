import Regla

/- Las ocho familias de la primera etapa de la recomputación de Orden.
La selección de u se hace *dentro* de los veinte, antes de cualquier
restricción sobre el exterior. No hace falta invertir el grafo para 4,3. -/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 1500000

def TipoOrden (a b t : ℕ) : Prop :=
  (t=14 ∧ ((a=1 ∧ b=4) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=4 ∧ b=1))) ∨
  (t=13 ∧ ((a=2 ∧ b=4) ∨ (a=3 ∧ b=3) ∨ (a=4 ∧ b=2))) ∨
  (t=12 ∧ a=4 ∧ b=3)

theorem seleccionVeinte (X : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn X 5)
    (hu : X.card = 20) (cap : D.arcsIn X ≤ 70) :
    ∃ u, MinInterno D X u ∧ D.NoIndepIn (D.nonIn X u) 4 ∧
      TipoOrden (D.outIn X u).card (D.inIn X u).card (D.nonIn X u).card := by
  let p : ℕ → Prop := fun n => ∃ u ∈ X, D.degIn X u = n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  have ex : ∃ n, p n := ⟨_,x,hx,rfl⟩
  obtain ⟨u,hu',d⟩ := Nat.find_spec ex
  have minU (y : V) (hy : y ∈ X) : D.degIn X u ≤ D.degIn X y :=
    d.trans_le (Nat.find_min' ex ⟨y,hy,rfl⟩)
  obtain ⟨a,b,c,h⟩ := local_bounds ht hn forces_4_15 hu'
  by_cases sm : D.degIn X u ≤ 6
  · have := D.degIn_eq X u
    exact ⟨u,⟨hu',minU⟩,hn.nonIn hu',by unfold TipoOrden; omega⟩
  have lo (y : V) (hy : y ∈ X) : 7 ≤ D.degIn X y := le_trans (by omega) (minU y hy)
  have sum : (∑ y ∈ X, D.degIn X y) = D.arcsIn X + D.arcsIn X := by
    simp only [D.degIn_eq, sum_add_distrib, D.sum_card_inIn, D.sum_card_outIn]
  have seven (y : V) (hy : y ∈ X) : D.degIn X y = 7 := by
    have eq : (∑ _y ∈ X, (7:ℕ)) = 140 := by rw [sum_const,hu]; decide
    have total := sum_le_sum lo
    by_contra h'
    have lt := sum_lt_sum lo ⟨y,hy,lt_of_le_of_ne (lo y hy) (Ne.symm h')⟩
    omega
  have high : ∃ z ∈ X, 4 ≤ (D.outIn X z).card := by
    by_contra! h'
    have t := sum_le_sum (s:=X) (f:=fun z => (D.outIn X z).card)
      (g:=fun _ => 3) (fun z hz => Nat.le_of_lt_succ (h' z hz))
    rw [D.sum_card_outIn,sum_const,hu,smul_eq_mul] at t
    have total := sum_le_sum lo
    rw [sum_const,hu,smul_eq_mul,sum] at total
    omega
  obtain ⟨z,hz,k⟩ := high
  have f := seven z hz
  obtain ⟨ao,ai,_,sz⟩ := local_bounds ht hn forces_4_15 hz
  have dg := D.degIn_eq X z
  exact ⟨z,⟨hz,fun y hy => f.trans_le (lo y hy)⟩,hn.nonIn hz,by unfold TipoOrden; omega⟩

theorem entradaC8 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (low : D.degIn U v = 9)
    (cap : D.arcsIn (D.nonIn U v) ≤ 70) :
    let X := D.nonIn U v
    X.card = 20 ∧ D.NoIndepIn X 5 ∧
    ∃ u, MinInterno D X u ∧ D.NoIndepIn (D.nonIn X u) 4 ∧
      TipoOrden (D.outIn X u).card (D.inIn X u).card (D.nonIn X u).card := by
  obtain ⟨a,b,_⟩ := dominioVeinte D U ht hn hu hv low cap
  exact ⟨a,b,seleccionVeinte D _ ht b a cap⟩

end K63.Puro.Red31
#print axioms K63.Puro.Red31.entradaC8
#check K63.Puro.Red31.entradaC8
#print K63.Puro.Red31.TipoOrden
