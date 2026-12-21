import Inversion
import ParejaRaiz

/-!
En la raíz v elegida antes de invertir, la forma del enlace se obtiene
sin imponer otra condición a w. En una de las dos orientaciones todas
las columnas tienen peso tres. Las filas conservan el presupuesto dos.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2400000

def Representacion (U : Finset V) (v : V) : Prop :=
  ∃ (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool),
    Enlace D U v a b (fun i j => H i j = true) ∧
    (∀ j, (∑ i : Fin 5, (H i j).toNat) = 3) ∧
    (∑ i : Fin 5, (((∑ j : Fin 5, (H i j).toNat) : ℤ)-3)^2) ≤ 2

private theorem listar (S : Finset V) (h : S.card = 5) :
    ∃ a : Fin 5 → V, Function.Injective a ∧ ∀ x, x ∈ S ↔ ∃ i, a i = x := by
  let e : Fin 5 ≃ S := (Finset.equivFinOfCardEq h).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

private theorem sumaLista {M : Type} [AddCommMonoid M] (S : Finset V) (a : Fin 5 → V)
    (inj : Function.Injective a) (sur : ∀ x, x ∈ S ↔ ∃ i, a i = x) (f : V → M) :
    (∑ x ∈ S, f x) = ∑ i : Fin 5, f (a i) := by
  have eq : S = univ.image a := by ext x; simp [sur x]
  rw [eq,sum_image (fun _ _ _ _ h => inj h)]

private theorem sumaDosLados (U : Finset V) (v : V) (a b : Fin 5 → V)
    (H : Fin 5 → Fin 5 → Bool) (h : Enlace D U v a b (fun i j => H i j = true))
    (f : V → ℤ) :
    (∑ w ∈ D.nbIn U v, f w) = (∑ i : Fin 5, f (a i)) + ∑ j : Fin 5, f (b j) := by
  have eq : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_nbIn, mem_union, mem_outIn, mem_inIn, Adj]
    tauto
  have dis : Disjoint (D.outIn U v) (D.inIn U v) :=
    disjoint_left.mpr fun x hx hy => D.asymm v x (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  obtain ⟨ia,ib,oa,ob,_⟩ := h
  rw [eq,sum_union dis,sumaLista _ a ia oa,sumaLista _ b ib ob]

/-- Cada fila cuenta exactamente los ciclos por el arco correspondiente. -/
theorem multiplicidadFila (U : Finset V) (v : V) (ht : ¬ D.HasTT) (a b : Fin 5 → V)
    (H : Fin 5 → Fin 5 → Bool) (h : Enlace D U v a b (fun i j => H i j = true))
    (i : Fin 5) :
    multiplicidadArco D U v (a i) = ((∑ j : Fin 5, (H i j).toNat) : ℤ) := by
  obtain ⟨_,ib,oa,ob,arco⟩ := h
  have va := (mem_outIn.mp ((oa (a i)).mpr ⟨i,rfl⟩)).2
  have no : D.outIn U v ∩ D.inIn U (a i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact ht ⟨v,x,a i,(mem_outIn.mp hx).2,(mem_inIn.mp hy).2,va⟩
  have eq : D.outIn U (a i) ∩ D.inIn U v = (D.inIn U v).filter (D.arc (a i)) := by
    ext x
    simp only [mem_filter,mem_outIn,mem_inIn,mem_inter]
    tauto
  rw [multiplicidadArco,camino,camino,no,card_empty,Nat.cast_zero,zero_add,eq,card_filter,
      sumaLista _ b ib ob]
  rw [castSumaM]
  refine sum_congr rfl fun j _ => ?_
  by_cases t : D.arc (a i) (b j)
  · simp [t,(arco i j).mpr t]
  have n : H i j ≠ true := mt (arco i j).mp t
  simp [t,Bool.eq_false_iff.mpr n]

theorem multiplicidadColumna (U : Finset V) (v : V) (ht : ¬ D.HasTT) (a b : Fin 5 → V)
    (H : Fin 5 → Fin 5 → Bool) (h : Enlace D U v a b (fun i j => H i j = true))
    (j : Fin 5) :
    multiplicidadArco D U v (b j) = ((∑ i : Fin 5, (H i j).toNat) : ℤ) := by
  have ht' : ¬ (Check20.flip D).HasTT := by
    rintro ⟨x,y,z,xy,yz,xz⟩
    exact ht ⟨z,y,x,yz,xy,xz⟩
  have eq := multiplicidadFila (Check20.flip D) U v ht' b a (fun i j => H j i)
    (transpone D U v a b (fun i j => H i j = true) h) j
  simp only [multiplicidadArco,inv_cam] at eq ⊢
  rw [add_comm]
  exact eq

private theorem pequenoCero (f : Fin 5 → ℤ) (s : ∑ i, f i = 0)
    (q : (∑ i, (f i)^2) ≤ 1) : ∀ i, f i = 0 := by
  have p (S : Finset (Fin 5)) : Even (∑ i ∈ S, ((f i)^2 + f i)) := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]; exact ⟨0, by simp⟩
    | @insert x S hx ih =>
      rw [sum_insert hx]
      have r : Even ((f x)^2 + f x) := by
        rw [show (f x)^2 + f x = f x * (f x + 1) by ring]
        exact Int.even_mul_succ_self _
      exact r.add ih
  have t := p univ
  rw [sum_add_distrib,s,add_zero] at t
  obtain ⟨k,hk⟩ := t
  intro i
  have h : (f i)^2 ≤ ∑ j, (f j)^2 :=
    single_le_sum (fun j _ => sq_nonneg (f j)) (mem_univ i)
  have := sq_nonneg (f i)
  exact sq_eq_zero_iff.mp (by omega)

/-- La orientación se elige una sola vez. Los índices a y b no fijan
de antemano un orden dentro de cada semivecindad. -/
theorem orientarEnlace (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ z ∈ U, D.degIn U z = 10) {v : V}
    (hv : v ∈ U) (e : D.arcsIn (D.nonIn U v) = 65) (q : dispersionRaiz D U v ≤ 2) :
    Representacion D U v ∨ Representacion (Check20.flip D) U v := by
  have d := reg v hv
  rw [D.degIn_eq] at d
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  obtain ⟨a,ia,oa⟩ := listar (D.outIn U v) (by omega)
  obtain ⟨b,ib,ob⟩ := listar (D.inIn U v) (by omega)
  let H (i j : Fin 5) : Bool := decide (D.arc (a i) (b j))
  have h : Enlace D U v a b (fun i j => H i j = true) :=
    ⟨ia,ib,oa,ob,fun i j => by simp [H]⟩
  let r (i : Fin 5) : ℤ := ((∑ j : Fin 5, (H i j).toNat) : ℤ)-3
  let c (j : Fin 5) : ℤ := ((∑ i : Fin 5, (H i j).toNat) : ℤ)-3
  have total : (∑ i, r i) + (∑ j, c j) = 0 := by
    have z := desviacionesCero D U ht hn hu reg hv e
    rw [sumaDosLados D U v a b H h] at z
    simp only [multiplicidadFila D U v ht a b H h,multiplicidadColumna D U v ht a b H h] at z
    exact z
  have eq : (∑ i, r i) = ∑ j, c j := by
    simp only [r,c,sum_sub_distrib]
    rw [sum_comm]
  have carga : (∑ i, (r i)^2) + (∑ j, (c j)^2) ≤ 2 := by
    rw [dispersionRaiz,sumaDosLados D U v a b H h] at q
    simp only [multiplicidadFila D U v ht a b H h,multiplicidadColumna D U v ht a b H h] at q
    exact q
  have rn : 0 ≤ ∑ i, (r i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have cn : 0 ≤ ∑ j, (c j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases col : (∑ j, (c j)^2) ≤ 1
  · left
    refine ⟨a,b,H,h,?_,show (∑ i, (r i)^2) ≤ 2 by omega⟩
    intro j
    have z := pequenoCero c (by omega) col j
    unfold c at z
    rw [←castSumaM] at z; omega
  · right
    refine ⟨b,a,(fun i j => H j i),transpone D U v a b _ h,?_,
       show (∑ j, (c j)^2) ≤ 2 by omega⟩
    intro i
    have z := pequenoCero r (by omega) (by omega) i
    unfold r at z
    rw [←castSumaM] at z
    exact (show (∑ j : Fin 5, (H i j).toNat) = 3 by omega)

theorem orientarPar (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ z ∈ U, D.degIn U z = 10) {v w : V}
    (p : EleccionPar D U 2 v w) :
    Representacion D U v ∨ Representacion (Check20.flip D) U v :=
  orientarEnlace D U ht hn hu reg p.1 p.2.2.1 p.2.2.2.2.2.1

end K63.Puro.Red31
#print axioms K63.Puro.Red31.multiplicidadFila
#print axioms K63.Puro.Red31.multiplicidadColumna
#print axioms K63.Puro.Red31.orientarEnlace
#print axioms K63.Puro.Red31.orientarPar
