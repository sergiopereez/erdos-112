import OrdenSAT
import UmbralSAT

/-! Una sola pareja de vértices y una sola orientación. Se distinguen las
condiciones matemáticas y el posterior paso a variables DIMACS. -/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

def CondicionesSAT (U : Finset V) (v w : V) : Prop :=
  ¬ D.HasTT ∧ D.NoIndepIn U 6 ∧
    (∀ x ∈ U, (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5) ∧
    (∀ x ∈ U, ∀ y ∈ D.nonIn U x, (D.nbIn U x ∩ D.nbIn U y).card ≤ 4 ∧
      perfilSAT (sal D U x y) (ent D U x y) (camino D U x y) (camino D U y x)) ∧
    (∀ x ∈ U, 15 ≤ triangulosSAT D U x ∧ triangulosSAT D U x ≤ 17) ∧
    (∑ x ∈ U, (triangulosSAT D U x - 15)) ≤ 9 ∧
    (∑ x ∈ U, ((if 16 ≤ triangulosSAT D U x then 1 else 0 : ℕ) +
      (if 17 ≤ triangulosSAT D U x then 1 else 0 : ℕ))) ≤ 9 ∧
    4 ≤ ((D.nonIn U v).filter fun y => sal D U v y = 2 ∧ ent D U v y = 2).card ∧
  ∃ (k : Fin 6) (a b : Fin 5 → V) (x : Fin 19 → V) (i : Fin 19),
    Enlace D U v a b (fun r s => Auditoria112.tipo k r s = true) ∧
    Function.Injective x ∧ (∀ y, y ∈ D.nonIn U v ↔ ∃ j, x j = y) ∧ x i = w ∧
    Monotone (fun j => firma D a b (x j)) ∧
    (if k.val < 4 then 232 else 230) ≤ ∑ y ∈ D.nonIn U v,
      pesoSAT (sal D U v y) (ent D U v y) (camino D U v y) (camino D U y v)

theorem satisface (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : Regular65 D U) (c : Cortas D U) {v w : V}
    (p : EleccionPar D U 2 v w) (t : Rotulada D U v w) :
    CondicionesSAT D U v w := by
  obtain ⟨d,o,ta,tb,tc,m,_⟩ := restriccionesSAT D U ht hn hu reg.1 c reg.2 p
  obtain ⟨k,a,b,x,i,e,h,g,q,s⟩ := t
  exact ⟨ht,hn,d,o,ta,tb,tc,m,k,a,b,x,i,e,h,g,q,s,umbralSeisSAT D U ht hn hu reg.1 p k a b e⟩

theorem eleccionGlobal (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    ∃ v w G, Elegida D U v w G ∧ D.arcsIn (D.nonIn U v) ≤ 65 ∧
      (Regular65 D U → Cortas D U →
        EleccionPar D U (techoV D U) v w ∧ EleccionPar G U (techoV D U) v w ∧
        ((¬ Igualdad D U ∨ PasoEntero D U) → CondicionesSAT G U v w)) := by
  obtain ⟨v,w,G,h,e,r⟩ := reglaYRotulo D U ht hn hu
  refine ⟨v,w,G,h,e,?_⟩
  intro reg c
  obtain ⟨hs,hg,ng,ru,_⟩ := h
  have p := (ru.2.2 reg).2.2.2 c
  have q : EleccionPar G U (techoV D U) v w := by
    rcases hs with z|z
    · rwa [z]
    · rw [z]; exact (inv_par D U _ v w).mpr p
  refine ⟨p,q,?_⟩
  intro n
  obtain ⟨_,q2,t⟩ := r reg c n
  have reg' : Regular65 G U := by
    rcases hs with z|z
    · rwa [z]
    · rw [z]; simpa only [Regular65,inv_deg,inv_non,inv_e] using reg
  have c' : Cortas G U := by
    rcases hs with z|z
    · rwa [z]
    · rw [z]; exact (inv_cortas D U).mpr c
  exact satisface G U hg ng hu reg' c' q2 t

/-- La implicación final conserva explícitos los dos pasos no formalizados. -/
theorem exclusionCondicional (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : Regular65 D U) (c : Cortas D U)
    (paso : PasoEntero D U)
    (cierre : ∀ (G : OGraph V) (v w : V), ¬ CondicionesSAT G U v w) : False := by
  obtain ⟨v,w,G,_,_,r⟩ := eleccionGlobal D U ht hn hu
  exact cierre G v w ((r reg c).2.2 (Or.inr paso))

end K63.Puro.Red31
#print axioms K63.Puro.Red31.eleccionGlobal
#print axioms K63.Puro.Red31.exclusionCondicional
#check K63.Puro.Red31.eleccionGlobal
#check K63.Puro.Red31.exclusionCondicional
#print K63.Puro.Red31.CondicionesSAT
