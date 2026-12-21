import Nucleo71
import Raiz
import Corte20
namespace K63.Puro.Red31
open Finset OGraph K63.Puro.Check20
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 1000000
theorem inv_inv : Check20.flip (Check20.flip D) = D := rfl
@[simp] theorem inv_out (U : Finset V) (x : V) :
    (Check20.flip D).outIn U x = D.inIn U x := by
  ext y
  simp only [mem_outIn,mem_inIn,Check20.flip]
@[simp] theorem inv_in (U : Finset V) (x : V) :
    (Check20.flip D).inIn U x = D.outIn U x := by
  ext y
  simp only [mem_inIn,mem_outIn,Check20.flip]
@[simp] theorem inv_non (U : Finset V) (x : V) :
    (Check20.flip D).nonIn U x = D.nonIn U x := by
  ext y
  simp only [mem_nonIn,Adj,Check20.flip,or_comm]
@[simp] theorem inv_nb (U : Finset V) (x : V) :
    (Check20.flip D).nbIn U x = D.nbIn U x := by
  ext y
  simp only [mem_nbIn,Adj,Check20.flip,or_comm]

@[simp] theorem inv_deg (U : Finset V) (x : V) :
    (Check20.flip D).degIn U x = D.degIn U x := by simp only [degIn,inv_nb]
@[simp] theorem inv_e (U : Finset V) : (Check20.flip D).arcsIn U = D.arcsIn U := by
  rw [←(Check20.flip D).sum_card_outIn,←D.sum_card_inIn]
  simp only [inv_out]
theorem inv_free (U : Finset V) (r : ℕ) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U r) :
    ¬ (Check20.flip D).HasTT ∧ (Check20.flip D).NoIndepIn U r := by
  constructor
  · rintro ⟨x,y,z,xy,yz,xz⟩
    exact ht ⟨z,y,x,yz,xy,xz⟩
  · exact fun W hw k hi => hn W hw k (fun x hx y hy => hi y hy x hx)
@[simp] theorem inv_sal (U : Finset V) (x y : V) :
    sal (Check20.flip D) U x y = ent D U x y := by simp only [sal,ent,inv_out]
@[simp] theorem inv_ent (U : Finset V) (x y : V) :
    ent (Check20.flip D) U x y = sal D U x y := by simp only [sal,ent,inv_in]
@[simp] theorem inv_cam (U : Finset V) (x y : V) :
    camino (Check20.flip D) U x y = camino D U y x := by simp only [camino,inv_out,inv_in,inter_comm]
@[simp] theorem inv_fila (U : Finset V) (x : V) :
    cuentaFila (Check20.flip D) U x = cuentaFila D U x := by
  simp only [cuentaFila,saldo,inv_sal,inv_ent,inv_cam,←sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring
@[simp] theorem inv_disp (U : Finset V) (x : V) :
    dispersionRaiz (Check20.flip D) U x = dispersionRaiz D U x := by
  simp only [dispersionRaiz,inv_nb,multiplicidadArco,inv_cam]
  exact sum_congr rfl fun y _ => by ring
@[simp] theorem inv_DD (U : Finset V) (x y : V) :
    DosDos (Check20.flip D) U x y ↔ DosDos D U x y := by
  simp only [DosDos,inv_non,inv_sal,inv_ent]
  tauto
@[simp] theorem inv_pares (U : Finset V) (x : V) :
    parejas22 (Check20.flip D) U x = parejas22 D U x := by simp only [parejas22,inv_DD]
theorem inv_cortas (U : Finset V) : Cortas (Check20.flip D) U ↔ Cortas D U := by
  simp only [Cortas,inv_non]

theorem dominioVeinte (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (low : D.degIn U v = 9)
    (cap : D.arcsIn (D.nonIn U v) ≤ 70) :
    let X := D.nonIn U v
    X.card = 20 ∧ D.NoIndepIn X 5 ∧ ¬ D.HasTT ∧ D.arcsIn X ≤ 70 ∧
    (Check20.flip D).nonIn U v = X ∧ (Check20.flip D).NoIndepIn X 5 ∧
    ¬ (Check20.flip D).HasTT ∧ (Check20.flip D).arcsIn X ≤ 70 := by
  have card := unionDegree D U hv
  have no := hn.nonIn hv
  have h := inv_free D _ 5 ht no
  exact ⟨by omega,no,ht,cap,inv_non D U v,h.2,h.1,by rw [inv_e]; exact cap⟩

def Enlace (U : Finset V) (v : V) (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Prop) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
  (∀ x, x ∈ D.outIn U v ↔ ∃ i, a i = x) ∧
  (∀ x, x ∈ D.inIn U v ↔ ∃ j, b j = x) ∧
  (∀ i j, H i j ↔ D.arc (a i) (b j))

theorem transpone (U : Finset V) (v : V) (a b : Fin 5 → V)
    (H : Fin 5 → Fin 5 → Prop) (h : Enlace D U v a b H) :
    Enlace (Check20.flip D) U v b a (fun i j => H j i) := by
  obtain ⟨ia,ib,oa,ob,h⟩ := h
  unfold Enlace
  rw [inv_out,inv_in]
  exact ⟨ib,ia,ob,oa,fun i j => h j i⟩
end K63.Puro.Red31
#print axioms K63.Puro.Red31.inv_fila
#print axioms K63.Puro.Red31.dominioVeinte
#print axioms K63.Puro.Red31.transpone
