import ClasificarCuatro
import RepresentacionIgual
import PerfilIgual
import SeleccionSeis

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2400000

def DeCuatro (U : Finset V) (v : V) (k : Fin 4) : Prop :=
  ∃ (a b : Fin 5 → V), Enlace D U v a b (fun i j => Auditoria112.tipo4 k i j = true)

private theorem doble {f : Fin 5 → ℕ} (h : PesosIgual f) :
    Auditoria112.variacion f = 2 := by
  obtain ⟨p,h0,h1,h2,h3,h4⟩ := h
  unfold Auditoria112.variacion
  rw [← Equiv.sum_comp p (fun j => ((f j:ℤ)-3)^2), Fin.sum_univ_five]
  simp only [h0,h1,h2,h3,h4]
  decide

theorem cuatroIgualdad (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (eq : Igualdad D U) {v : V} (hv : v ∈ U) :
    ∃ k, DeCuatro D U v k := by
  have hs : ∀ x ∈ U, ∀ y ∈ D.nonIn U x, sal D U x y ≤ 2 ∧ ent D U x y ≤ 2 := by
    intro x hx y hy
    obtain ⟨_,e,q⟩ := perfilesIgualdad D U ht hn hu reg c eq hx hy
    exact ⟨q,e ▸ q⟩
  obtain ⟨a,b,H,⟨ia,ib,oa,ob,h⟩,s⟩ := enlaceIgual D U ht hn hu reg eq hs hv
  obtain ⟨k,p,q,l⟩ := Auditoria112.cuatro H s.col s.sumaC (doble s.ordenC)
    (doble s.ordenF) s.cruceF s.cruceC
  refine ⟨k,a ∘ p,b ∘ q,ia.comp p.injective,ib.comp q.injective,?_,?_,?_⟩
  · intro x
    rw [oa]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i,congrArg a (p.apply_symm_apply i)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
  · intro x
    rw [ob]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨q.symm i,congrArg b (q.apply_symm_apply i)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨q i,rfl⟩
  · intro i j
    change Auditoria112.tipo4 k i j = true ↔ D.arc (a (p i)) (b (q j))
    rw [← l i j]
    exact h (p i) (q j)

/-- Disyunción formal anterior al puente con los cuatro sistemas enteros. -/
theorem desgloseC (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x)) :
    (Igualdad D U ∧ ∀ v ∈ U, ∃ k, DeCuatro D U v k) ∨
    (∃ v w G, Elegida D U v w G ∧ EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧
      DeLasSeis G U v) := by
  by_cases eq : Igualdad D U
  · exact Or.inl ⟨eq,fun _ hv => cuatroIgualdad D U ht hn hu reg c eq hv⟩
  exact Or.inr (seleccionSeis D U ht hn hu reg c m eq)
end K63.Puro.Red31
#print axioms K63.Puro.Red31.cuatroIgualdad
#print axioms K63.Puro.Red31.desgloseC
#check K63.Puro.Red31.desgloseC
#print Auditoria112.fila4
