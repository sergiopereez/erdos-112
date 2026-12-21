import CuatroRestantes
import CensoOrden
import Prioridad
import Certificados

namespace K63.Puro.Red31
open Finset OGraph Auditoria112.Cert
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

def Ajusta (k : Fin 4) (x : ℕ → ℕ) : Prop :=
  Cumple (if k.val = 0 then Tipo1.sistema else if k.val = 1 then Tipo2.sistema
    else if k.val = 2 then Tipo3.sistema else Tipo4.sistema) x

/-- Única obligación geométrica del argumento con los certificados enteros.
El tipo k+1 es máximo entre los elegidos en los vértices del grafo. -/
def PasoEntero (U : Finset V) : Prop :=
  Igualdad D U → ∀ v ∈ U, ∀ k : Fin 4, DeCuatro D U v k →
  (∀ z ∈ U, ∃ l ≤ k, DeCuatro D U z l) → ∃ x, Ajusta k x

theorem excluyeIgualdad (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (paso : PasoEntero D U) : ¬ Igualdad D U := by
  intro eq
  have typ := fun v hv => cuatroIgualdad D U ht hn hu reg c eq (v:=v) hv
  let S := (univ : Finset (Fin 4)).filter fun k => ∃ v ∈ U, DeCuatro D U v k
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨j,hj⟩ := typ u hu'
  have sn : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,u,hu',hj⟩⟩
  let k := S.max' sn
  have km : k ∈ S := max'_mem _ _
  obtain ⟨_,v,hv,b⟩ := mem_filter.mp km
  have tope (z : V) (hz : z ∈ U) : ∃ l ≤ k, DeCuatro D U z l := by
    obtain ⟨l,hl⟩ := typ z hz
    have lm : l ∈ S := mem_filter.mpr ⟨mem_univ _,z,hz,hl⟩
    exact ⟨l,le_max' _ _ lm,hl⟩
  obtain ⟨x,hx⟩ := paso eq v hv k b tope
  unfold Ajusta at hx
  split_ifs at hx
  · exact certificado1 x hx
  · exact certificado2 x hx
  · exact certificado3 x hx
  · exact certificado4 x hx

theorem eleccionAuditada (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x))
    (paso : PasoEntero D U) :
    ∃ v w G, Elegida D U v w G ∧ EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧
      DeLasSeis G U v :=
  seleccionSeis D U ht hn hu reg c m (excluyeIgualdad D U ht hn hu reg c paso)
end K63.Puro.Red31
#print K63.Puro.Red31.PasoEntero
#print axioms K63.Puro.Red31.eleccionAuditada
#check K63.Puro.Red31.eleccionAuditada

