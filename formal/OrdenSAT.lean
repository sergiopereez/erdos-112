import Auditoria
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2000000

theorem techoElegido (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (h : MinAlto D U v) :
    D.arcsIn (D.nonIn U v) ≤ 65 := by
  rcases doce65 D U ht hn hu with ⟨z,hz,d,e⟩|t
  · exact (h.2.2 z hz d).trans (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) t)
  obtain ⟨hu',d,e⟩ := mem_filter.mp hz
  exact (h.2.2 z hu' d).trans_eq e

noncomputable def act (a b : V) : Bool := decide (D.arc a b)
noncomputable def firma (a b : Fin 5 → V) (y : V) : List Bool :=
  List.ofFn (fun j => act D y (a j)) ++ List.ofFn (fun j => act D (b j) y) ++
  List.ofFn (fun j => act D (a j) y) ++ List.ofFn (fun j => act D y (b j))
theorem largoFirma (a b : Fin 5 → V) (y : V) : (firma D a b y).length = 20 := by
  simp [firma]

def Rotulada (U : Finset V) (v w : V) : Prop :=
  ∃ (k : Fin 6) (a b : Fin 5 → V) (x : Fin 19 → V) (i : Fin 19),
    Enlace D U v a b (fun r s => Auditoria112.tipo k r s = true) ∧
    Function.Injective x ∧ (∀ y, y ∈ D.nonIn U v ↔ ∃ j, x j = y) ∧ x i = w ∧
    Monotone (fun j => firma D a b (x j))

theorem rotular (U : Finset V) (hu : U.card = 30) {v w : V}
    (p : EleccionPar D U 2 v w) (t : DeLasSeis D U v) : Rotulada D U v w := by
  obtain ⟨k,a,b,h⟩ := t
  obtain ⟨hv,d,_,_,_,_,_,⟨hw,_⟩,_⟩ := p
  have card : (D.nonIn U v).card = 19 := by have := unionDegree D U hv; omega
  let e : Fin 19 ≃ D.nonIn U v := (Finset.equivFinOfCardEq card).symm
  let f (i : Fin 19) := firma D a b (e i).val
  let u := (Tuple.sort f).trans e
  obtain ⟨i,hi⟩ := u.surjective ⟨w,hw⟩
  refine ⟨k,a,b,fun j => (u j).val,i,h,Subtype.val_injective.comp u.injective,?_,
    congrArg Subtype.val hi,Tuple.monotone_sort f⟩
  intro y
  constructor
  · intro hy
    obtain ⟨j,hj⟩ := u.surjective ⟨y,hy⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (u j).property

theorem reglaYRotulo (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    ∃ v w G, Elegida D U v w G ∧ D.arcsIn (D.nonIn U v) ≤ 65 ∧
    (Regular65 D U → Cortas D U → (¬ Igualdad D U ∨ PasoEntero D U) →
       EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧ Rotulada G U v w) := by
  obtain ⟨v,w,G,h,r⟩ := reglaCompleta D U ht hn hu
  refine ⟨v,w,G,h,techoElegido D U ht hn hu h.2.2.2.1.1,?_⟩
  intro reg c n
  obtain ⟨p,q,z⟩ := r reg c (n.elim id (excluyeIgualdad D U ht hn hu reg.1 c))
  exact ⟨p,q,rotular G U hu q z⟩

end K63.Puro.Red31
#print axioms K63.Puro.Red31.reglaYRotulo
#check K63.Puro.Red31.reglaYRotulo
#print K63.Puro.Red31.Rotulada
