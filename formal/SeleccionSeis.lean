import Regla
import Representacion
import Clasificar

/-! Regla única para las elecciones de las seis instancias. La única
condición adicional (exclusión de Igualdad) es visible en el enunciado.
El código de desempate compara el enlace, no dos objetos independientes. -/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2400000

def DeLasSeis (U : Finset V) (v : V) : Prop :=
  ∃ (k : Fin 6) (a b : Fin 5 → V), Enlace D U v a b (fun i j => Auditoria112.tipo k i j = true)

theorem deRepresentacion (U : Finset V) (v : V) (h : Representacion D U v) :
    DeLasSeis D U v := by
  obtain ⟨a,b,H,⟨ia,ib,oa,ob,h⟩,col,en⟩ := h
  obtain ⟨k,p,q,s⟩ := Auditoria112.seis H col en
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
    change Auditoria112.tipo k i j = true ↔ D.arc (a (p i)) (b (q j))
    rw [← s i j]
    exact h (p i) (q j)

noncomputable def codigoC (U : Finset V) (G : OGraph V) (v _w : V) : ℕ :=
  if Representacion G U v then 0 else 1

def Elegida (U : Finset V) (v w : V) (G : OGraph V) : Prop :=
  (G = D ∨ G = Check20.flip D) ∧ ¬ G.HasTT ∧ G.NoIndepIn U 6 ∧
  Regla D U v w ∧ Regla G U v w ∧ Sentido G U v w (codigoC U)

/-- Para toda instancia, se escoge una sola pareja y se decide una única orientación.
Los requisitos propios de la rama C se activan sólo bajo sus hipótesis. -/
theorem reglaCompleta (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    ∃ v w G, Elegida D U v w G ∧
    (Regular65 D U → Cortas D U → ¬ Igualdad D U →
       EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧ DeLasSeis G U v) := by
  obtain ⟨v,w,G,r,hg,a,b,r',s⟩ := eleccionUnica D U ht hn hu (codigoC U)
  refine ⟨v,w,G,⟨hg,a,b,r,r',s⟩,?_⟩
  intro reg c h
  have p := (r.2.2 reg).2.2.2 c
  rw [techoV,ite_eq_right h] at p
  have k : EleccionPar G U 2 v w := by
    rcases hg with he | he
    · rwa [he]
    · rw [he]; exact (inv_par D U _ v w).mpr p
  refine ⟨p,k,deRepresentacion G U v ?_⟩
  have eq : (G.inIn (G.nonIn U v) w).card = (G.outIn (G.nonIn U v) w).card := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,o,i,_⟩ := k
    exact i.trans o.symm
  have t := s.2 eq
  have pos : Representacion G U v ∨ Representacion (Check20.flip G) U v := by
    have d := orientarPar D U ht hn hu reg.1 p
    rcases hg with he|he
    · rwa [he]
    · rw [he,inv_inv]
      exact d.symm
  rcases pos with z|z
  · exact z
  · by_contra ng
    simp only [codigoC,ite_eq_right ng,ite_eq_left z] at t
    omega

theorem seleccionSeis (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x))
    (h : ¬ Igualdad D U) :
    ∃ v w G, Elegida D U v w G ∧ EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧
      DeLasSeis G U v := by
  obtain ⟨v,w,G,a,b⟩ := reglaCompleta D U ht hn hu
  exact ⟨v,w,G,a,b ⟨reg,m⟩ c h⟩
end K63.Puro.Red31
#print axioms K63.Puro.Red31.reglaCompleta
#print axioms K63.Puro.Red31.seleccionSeis
#check K63.Puro.Red31.reglaCompleta
#check K63.Puro.Red31.seleccionSeis
#print K63.Puro.Red31.EleccionPar
#print K63.Puro.Red31.Elegida
#print K63.Puro.Red31.Regla
#print K63.Puro.Red31.DeLasSeis
#print K63.Puro.Red31.Igualdad
#print Auditoria112.fila
