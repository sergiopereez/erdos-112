import SeleccionSeis

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

/-- Justificación de la prioridad usada en el recuento previo,
incluido el filtro aplicado a todos los vértices en la alternativa 4,2. -/
theorem preferencia42 (U : Finset V) {v w : V} {G : OGraph V} (h : Elegida D U v w G)
    (grado : G.degIn (G.nonIn U v) w = 6) :
    let X := G.nonIn U v
    TresTres G X w ∨
      ((G.outIn X w).card = 4 ∧ (G.inIn X w).card = 2 ∧
        ∀ x ∈ X, (G.outIn X x).card = 4 ∨ (G.inIn X x).card = 4) := by
  obtain ⟨_,ht,hn,_,reg,s⟩ := h
  let X := G.nonIn U v
  have hp : Prioridad G X w := reg.2.1
  have n : G.NoIndepIn X 5 := hn.nonIn reg.1.1
  change G.degIn X w = 6 at grado
  have balance : (G.inIn X w).card ≤ (G.outIn X w).card := s.1
  by_cases t : TresTres G X w
  · exact Or.inl t
  right
  have rule (x : V) (hx : x ∈ X) :
      (G.outIn X x).card = 4 ∨ (G.inIn X x).card = 4 := by
    obtain ⟨a,b,_,_⟩ := local_bounds ht n forces_4_15 hx
    by_contra! h
    obtain ⟨f,g⟩ := h
    have d := hp.1.2 x hx
    have := G.degIn_eq X x
    have dm : G.degIn X x = G.degIn X w := by omega
    exact t (hp.2 ⟨x,⟨hx,fun y hy => dm.trans_le (hp.1.2 y hy)⟩,by unfold TresTres; omega⟩)
  have := rule w hp.1.1
  have := G.degIn_eq X w
  exact ⟨by change (G.outIn X w).card = 4; omega,
         by change (G.inIn X w).card = 2; omega,rule⟩
end K63.Puro.Red31
#print axioms K63.Puro.Red31.preferencia42
#check K63.Puro.Red31.preferencia42
