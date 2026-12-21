import ReglaSAT

/-! La vía de diez fórmulas no presupone PasoEntero. -/
namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

private theorem cinco (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U) :
    (D.outIn U v).card = 5 ∧ (D.inIn U v).card = 5 := by
  have d := reg v hv
  rw [D.degIn_eq] at d
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  omega

def CondicionesCuatro (U : Finset V) (v : V) : Prop :=
  ¬ D.HasTT ∧
  (∀ x ∈ U, (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5) ∧
  (∀ x ∈ U, ∀ y ∈ D.nonIn U x,
    NuevePerfiles (sal D U x y) (ent D U x y) (camino D U x y) (camino D U y x)) ∧
  ∃ (k : Fin 4) (a b : Fin 5 → V) (x : Fin 19 → V),
    Enlace D U v a b (fun r s => Auditoria112.tipo4 k r s = true) ∧
    Function.Injective x ∧ (∀ y, y ∈ D.nonIn U v ↔ ∃ j, x j = y) ∧
    Monotone (fun j => firma D a b (x j))

theorem satisfaceCuatro (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10) (c : Cortas D U)
    (eq : Igualdad D U) {v : V} (hv : v ∈ U) : CondicionesCuatro D U v := by
  obtain ⟨k,a,b,h⟩ := cuatroIgualdad D U ht hn hu reg c eq hv
  have card : (D.nonIn U v).card = 19 := by
    have := unionDegree D U hv
    have := reg v hv
    omega
  let e : Fin 19 ≃ D.nonIn U v := (Finset.equivFinOfCardEq card).symm
  let f (i : Fin 19) := firma D a b (e i).val
  let u := (Tuple.sort f).trans e
  refine ⟨ht,fun _ hx => cinco D U ht hn reg hx,
    fun _ hx _ hy => (perfilesIgualdad D U ht hn hu reg c eq hx hy).1,
    k,a,b,fun j => (u j).val,h,Subtype.val_injective.comp u.injective,?_,Tuple.monotone_sort f⟩
  intro y
  constructor
  · intro hy
    obtain ⟨j,hj⟩ := u.surjective ⟨y,hy⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (u j).property

theorem diezSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : Regular65 D U) (c : Cortas D U) :
    (∀ v ∈ U, CondicionesCuatro D U v) ∨
    (∃ v w G, Elegida D U v w G ∧ CondicionesSAT G U v w) := by
  by_cases eq : Igualdad D U
  · exact Or.inl fun _ hv => satisfaceCuatro D U ht hn hu reg.1 c eq hv
  obtain ⟨v,w,G,h,_,t⟩ := eleccionGlobal D U ht hn hu
  exact Or.inr ⟨v,w,G,h,(t reg c).2.2 (Or.inl eq)⟩

theorem exclusionDiez (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : Regular65 D U) (c : Cortas D U)
    (cuatro : ∀ v ∈ U, ¬ CondicionesCuatro D U v)
    (seis : ∀ (G : OGraph V) (v w : V), ¬ CondicionesSAT G U v w) : False := by
  rcases diezSAT D U ht hn hu reg c with h | ⟨v,w,G,_,p⟩
  · obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < U.card)
    exact cuatro v hv (h v hv)
  · exact seis G v w p

end K63.Puro.Red31
#print axioms K63.Puro.Red31.satisfaceCuatro
#print axioms K63.Puro.Red31.diezSAT
#print axioms K63.Puro.Red31.exclusionDiez
#check K63.Puro.Red31.diezSAT
#check K63.Puro.Red31.exclusionDiez
#print K63.Puro.Red31.CondicionesCuatro
