import CuatroRestantes

/-!
Significado matemático de las cotas introducidas en encode.cpp.
La generación de cláusulas y la comprobación de archivos DRAT son externas.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2600000

def pesoSAT (i j k l : ℤ) : ℤ := 10 + 2*i*j - k*k - l*l

def perfilSAT (i j k l : ℤ) : Prop :=
  0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 4 ∧ 0 ≤ k ∧ k ≤ 4 ∧ 0 ≤ l ∧ l ≤ 4 ∧
  i+j+k+l ≤ 4 ∧ 1 ≤ i+k ∧ 1 ≤ i+l ∧ 1 ≤ j+k ∧ 1 ≤ j+l ∧
  0 ≤ pesoSAT i j k l ∧ pesoSAT i j k l ≤ 18

/-- El vértice x de un ciclo v→x→y→v es el sucesor de v. -/
noncomputable def triangulosSAT (U : Finset V) (v : V) : ℕ :=
  (((D.outIn U v) ×ˢ (D.inIn U v)).filter fun p => D.arc p.1 p.2).card

/-- Dada una pareja de vecinos adyacentes, solo un orden puede cerrar
un triángulo cíclico por v. -/
theorem ciclosSAT (ht : ¬ D.HasTT) {v x y : V} (hx : D.Adj x v) (hy : D.Adj y v)
    (hxy : D.Adj x y) :
    (D.arc v x ∧ D.arc x y ∧ D.arc y v ∧ ¬ D.arc v y) ∨
    (D.arc v y ∧ D.arc y x ∧ D.arc x v ∧ ¬ D.arc v x) := by
  rcases hx with a|a <;> rcases hy with b|b
  · exact (ht (D.hasTT_of_in a b hxy)).elim
  · exact Or.inr ⟨b,hxy.resolve_left (fun f => ht ⟨x,v,y,a,b,f⟩),a,D.asymm x v a⟩
  · exact Or.inl ⟨a,hxy.resolve_right (fun f => ht ⟨y,v,x,b,a,f⟩),b,D.asymm y v b⟩
  · exact (ht (D.hasTT_of_out a b hxy)).elim

private theorem cinco (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U) :
    (D.outIn U v).card = 5 ∧ (D.inIn U v).card = 5 := by
  have d := reg v hv
  rw [D.degIn_eq] at d
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  omega

private theorem contactos {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hn : D.NoIndepIn U 6) (hs : S.card = 5)
    {w : V} (hw : w ∈ D.nonIn U v) : 1 ≤ i w + k w := by
  have pos : 1 ≤ D.degIn S w := by
    by_contra! h
    have ind : D.IsIndep (insert w S) := by
      apply isIndep_insert P.si
      intro a ha aw
      have u : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
      exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
    have size := hn.card_lt (insert_subset (D.nonIn_subset U v hw) P.su) ind
    rw [card_insert_of_notMem (disjoint_right.mp P.sd hw), hs] at size
    omega
  rw [P.eq w]
  omega

private theorem limitesPeso (i j k l : ℤ) (a : 0 ≤ i) (b : 0 ≤ j) (c : 0 ≤ k)
    (d : 0 ≤ l) (e : 1 ≤ i+k) (f : 1 ≤ j+l) (g : i+j+k+l ≤ 4) :
    0 ≤ pesoSAT i j k l ∧ pesoSAT i j k l ≤ 18 := by
  have ric : i ≤ 3 := by omega
  have rjc : j ≤ 3 := by omega
  have rkc : k ≤ 3 := by omega
  have rlc : l ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases l <;> first | omega | decide

theorem admisibleSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    {v w : V} (hv : v ∈ U) (hw : w ∈ D.nonIn U v) :
    (D.nbIn U v ∩ D.nbIn U w).card ≤ 4 ∧
    perfilSAT (sal D U v w) (ent D U v w) (camino D U v w) (camino D U w v) := by
  obtain ⟨wu,ne,na⟩ := mem_nonIn.mp hw
  have vw : v ∈ D.nonIn U w := mem_nonIn.mpr
    ⟨hv,ne.symm,fun hvw => na ((D.adj_comm w v).mpr hvw)⟩
  have hs : sal D U w v = sal D U v w := by rw [sal,sal,inter_comm]
  have he : ent D U w v = ent D U v w := by rw [ent,ent,inter_comm]
  obtain ⟨a,b⟩ := cinco D U ht hn reg hv
  obtain ⟨a',b'⟩ := cinco D U ht hn reg wu
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨hi,hk⟩ := P.nn w
  obtain ⟨hj,hl⟩ := Q.nn w
  have ik := contactos P hn a hw
  have jl := contactos Q hn b hw
  have il := contactos (salidaM D ht hn w) hn a' vw
  have jk := contactos (entradaM D ht hn w) hn b' vw
  rw [hs] at il
  rw [he] at jk
  have top := techoComun D hv hu reg c ht hn hw
  constructor
  · have := shared D U na
    have := D.degIn_split U (show ¬ D.Adj v w from fun h => na ((D.adj_comm w v).mpr h))
    have := P.eq w
    have := Q.eq w
    omega
  exact ⟨hi,by omega,hj,by omega,hk,by omega,hl,by omega,top,ik,il,jk,jl,
    limitesPeso _ _ _ _ hi hj hk hl ik jl top⟩

private theorem cuentaCiclos (U : Finset V) (ht : ¬ D.HasTT)
    (v : V) :
    (∑ w ∈ D.nbIn U v, camino D U v w) = (triangulosSAT D U v : ℤ) := by
  have eq : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_nbIn,mem_union,mem_outIn,mem_inIn,Adj]
    tauto
  have dis : Disjoint (D.outIn U v) (D.inIn U v) :=
    disjoint_left.mpr fun x hx hy => D.asymm v x (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  have no : (∑ w ∈ D.outIn U v, camino D U v w) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    have h : D.outIn U v ∩ D.inIn U w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      exact ht ⟨v,x,w,(mem_outIn.mp hx).2,(mem_inIn.mp hy).2,(mem_outIn.mp hw).2⟩
    rw [camino,h,card_empty,Nat.cast_zero]
  have count (w : V) : D.outIn U v ∩ D.inIn U w = (D.outIn U v).filter (fun x => D.arc x w) := by
    ext x
    simp only [mem_inter,mem_outIn,mem_inIn,mem_filter]
    tauto
  rw [eq,sum_union dis,no,zero_add,triangulosSAT,card_filter,sum_product_right,castSumaM]
  refine sum_congr rfl fun w _ => ?_
  rw [camino,count,card_filter]

theorem identidadTriSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U) :
    50 + triangulosSAT D U v = D.arcsIn (D.nonIn U v) ∧ triangulosSAT D U v ≤ 17 := by
  have a := (cinco D U ht hn reg hv).1
  obtain ⟨hx,ca,_⟩ := corte30 D U ht hn hu reg hv
  have ca' := lemma2_out ht hn a
  have z : gasto D U (D.outIn U v) = 0 :=
    sum_eq_zero fun x h => by simp [falta,reg x (D.outIn_subset U v h)]
  have p := (salidaM D ht hn v).sumaN ht hn hv
  rw [cuentaCiclos D U ht v,z,a] at p
  omega

theorem triangulosGlobalSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    (∀ v ∈ U, 15 ≤ triangulosSAT D U v ∧ triangulosSAT D U v ≤ 17) ∧
    (∑ v ∈ U, (triangulosSAT D U v - 15)) ≤ 9 ∧
    (∑ v ∈ U, ((if 16 ≤ triangulosSAT D U v then 1 else 0 : ℕ) +
      (if 17 ≤ triangulosSAT D U v then 1 else 0 : ℕ))) ≤ 9 := by
  have p (v : V) (hv : v ∈ U) := identidadTriSAT D U ht hn hu reg hv
  have r (v : V) (hv : v ∈ U) : 15 ≤ triangulosSAT D U v ∧ triangulosSAT D U v ≤ 17 := by
    have := p v hv
    have := m v hv
    omega
  have e (v : V) (hv : v ∈ U) : triangulosSAT D U v - 15 + 65 = D.arcsIn (D.nonIn U v) := by
    have := p v hv
    have := r v hv
    omega
  have h := sum_congr rfl e
  rw [sum_add_distrib,sum_const,smul_eq_mul,hu] at h
  have := (techo1959 D U ht hn hu reg c).1
  refine ⟨r,by omega,?_⟩
  have ex (v : V) (hv : v ∈ U) :
      ((if 16 ≤ triangulosSAT D U v then 1 else 0 : ℕ) +
       (if 17 ≤ triangulosSAT D U v then 1 else 0 : ℕ)) = triangulosSAT D U v - 15 := by
    have := r v hv
    split_ifs <;> omega
  rw [sum_congr rfl ex]
  omega

/-- La suma de los pesos de las diecinueve firmas contiene la fila de
traza completa, sin redondeo ni estimación de las multiplicidades. -/
theorem identidadPesoSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V}
    (hv : v ∈ U) (e : D.arcsIn (D.nonIn U v) = 65) :
    (∑ y ∈ D.nonIn U v, pesoSAT (sal D U v y) (ent D U v y)
      (camino D U v y) (camino D U y v)) =
    230 + dispersionRaiz D U v + cuentaFila D U v := by
  obtain ⟨a,b⟩ := cinco D U ht hn reg hv
  obtain ⟨i,j,z⟩ := diagonal D U v a b
  have hx := (corte30 D U ht hn hu reg hv).1
  have dv := reg v hv
  have zero := desviacionesCero D U ht hn hu reg hv e
  unfold multiplicidadArco at zero
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at zero
  have dcard : (D.nbIn U v).card = 10 := dv
  rw [dcard] at zero
  have n := vecinosExactos D (U:=U) ht v
  rw [dv] at n
  norm_num at zero n
  have di : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  have cancel : (∑ y ∈ D.nbIn U v, (sal D U v y - ent D U v y)^2) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨s,t,_⟩ := ady D ht hy
    rw [s,t]; decide
  have eq (y : V) : pesoSAT (sal D U v y) (ent D U v y)
      (camino D U v y) (camino D U y v) =
      10 + saldo D U v y - (sal D U v y - ent D U v y)^2 := by
    unfold pesoSAT saldo
    ring
  rw [sum_congr rfl (fun y _ => eq y),sum_sub_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,hx,cuentaFila,parte D U hv (saldo D U v),
      parte D U hv (fun y => (sal D U v y - ent D U v y)^2),di,cancel]
  rw [i,j]
  norm_num
  omega

/-- El filtro se aplica a la misma raíz que en EleccionPar. -/
theorem umbralSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v w : V}
    (p : EleccionPar D U 2 v w) :
    230 + dispersionRaiz D U v ≤ ∑ y ∈ D.nonIn U v,
      pesoSAT (sal D U v y) (ent D U v y) (camino D U v y) (camino D U y v) := by
  obtain ⟨hv,_,e,_,h,_⟩ := p
  rw [identidadPesoSAT D U ht hn hu reg hv e]
  omega

theorem cuatroMarcasSAT (U : Finset V) {v w : V} (p : EleccionPar D U 2 v w) :
    4 ≤ ((D.nonIn U v).filter fun y => sal D U v y = 2 ∧ ent D U v y = 2).card := by
  have eq : ((D.nonIn U v).filter fun y => sal D U v y = 2 ∧ ent D U v y = 2) =
      U.filter fun y => DosDos D U v y := by
    ext y
    rw [mem_filter,mem_filter,DosDos]
    exact ⟨fun h => ⟨D.nonIn_subset U v h.1,h⟩,fun h => h.2⟩
  rw [eq]
  exact p.2.2.2.2.2.2.1
private theorem sumaListaSAT {M : Type} [AddCommMonoid M] (S : Finset V) (a : Fin 5 → V)
    (inj : Function.Injective a) (sur : ∀ x, x ∈ S ↔ ∃ i, a i = x) (f : V → M) :
    (∑ x ∈ S, f x) = ∑ i : Fin 5, f (a i) := by
  have eq : S = univ.image a := by ext x; simp [sur x]
  rw [eq,sum_image (fun _ _ _ _ h => inj h)]

private theorem sumaDosSAT (U : Finset V) (v : V) (a b : Fin 5 → V)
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
  rw [eq,sum_union dis,sumaListaSAT _ a ia oa,sumaListaSAT _ b ib ob]

/-- Varianza no normalizada que computa el generador a partir de las
cinco filas y las cinco columnas de la matriz elegida. -/
def dispersionMatrizSAT (H : Fin 5 → Fin 5 → Bool) : ℤ :=
  (∑ i, (((∑ j, (H i j).toNat) : ℤ)-3)^2) +
  (∑ j, (((∑ i, (H i j).toNat) : ℤ)-3)^2)

theorem dispersionEnlaceSAT (U : Finset V) (ht : ¬ D.HasTT) (v : V)
    (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool)
    (h : Enlace D U v a b (fun i j => H i j = true)) :
    dispersionRaiz D U v = dispersionMatrizSAT H := by
  rw [dispersionRaiz,sumaDosSAT D U v a b H h]
  simp only [multiplicidadFila D U v ht a b H h,multiplicidadColumna D U v ht a b H h,
    dispersionMatrizSAT]

theorem dispersionSeisSAT (k : Fin 6) :
    dispersionMatrizSAT (Auditoria112.tipo k) = if k.val < 4 then 2 else 0 := by
  unfold dispersionMatrizSAT
  simp only [Fin.sum_univ_five]
  fin_cases k <;> decide

theorem umbralSeisSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v w : V}
    (p : EleccionPar D U 2 v w) (k : Fin 6) (a b : Fin 5 → V)
    (h : Enlace D U v a b (fun i j => Auditoria112.tipo k i j = true)) :
    (if k.val < 4 then 232 else 230) ≤ ∑ y ∈ D.nonIn U v,
      pesoSAT (sal D U v y) (ent D U v y) (camino D U v y) (camino D U y v) := by
  have s := umbralSAT D U ht hn hu reg p
  rw [dispersionEnlaceSAT D U ht v a b (Auditoria112.tipo k) h,dispersionSeisSAT] at s
  split_ifs at * <;> omega

/-- Conjunto de restricciones numéricas de la codificación, todas para
la misma orientación y la misma raíz v. No presupone la segunda raíz
en el archivo de cláusulas. -/
theorem restriccionesSAT (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10) (c : Cortas D U)
    (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x)) {v w : V} (p : EleccionPar D U 2 v w) :
    (∀ x ∈ U, (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5) ∧
    (∀ x ∈ U, ∀ y ∈ D.nonIn U x, (D.nbIn U x ∩ D.nbIn U y).card ≤ 4 ∧
      perfilSAT (sal D U x y) (ent D U x y) (camino D U x y) (camino D U y x)) ∧
    (∀ x ∈ U, 15 ≤ triangulosSAT D U x ∧ triangulosSAT D U x ≤ 17) ∧
    (∑ x ∈ U, (triangulosSAT D U x - 15)) ≤ 9 ∧
    (∑ x ∈ U, ((if 16 ≤ triangulosSAT D U x then 1 else 0 : ℕ) +
      (if 17 ≤ triangulosSAT D U x then 1 else 0 : ℕ))) ≤ 9 ∧
    4 ≤ ((D.nonIn U v).filter fun y => sal D U v y = 2 ∧ ent D U v y = 2).card ∧
    230 + dispersionRaiz D U v ≤ ∑ y ∈ D.nonIn U v,
      pesoSAT (sal D U v y) (ent D U v y) (camino D U v y) (camino D U y v) := by
  obtain ⟨t,s,e⟩ := triangulosGlobalSAT D U ht hn hu reg c m
  exact ⟨fun _ hx => cinco D U ht hn reg hx,
    fun _ hx _ hy => admisibleSAT D U ht hn hu reg c hx hy,t,s,e,
    cuatroMarcasSAT D U p,umbralSAT D U ht hn hu reg p⟩

end K63.Puro.Red31
#print axioms K63.Puro.Red31.ciclosSAT
#print axioms K63.Puro.Red31.admisibleSAT
#print axioms K63.Puro.Red31.triangulosGlobalSAT
#print axioms K63.Puro.Red31.identidadPesoSAT
#print axioms K63.Puro.Red31.umbralSAT
#print axioms K63.Puro.Red31.cuatroMarcasSAT
#print axioms K63.Puro.Red31.dispersionSeisSAT
#print axioms K63.Puro.Red31.umbralSeisSAT
#check K63.Puro.Red31.umbralSeisSAT
#print axioms K63.Puro.Red31.restriccionesSAT
#check K63.Puro.Red31.restriccionesSAT
