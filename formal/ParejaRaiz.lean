import Raiz

/-!
En la rama regular con núcleos de al menos 65 arcos y parejas cortas,
la elección del centro y de la raíz dentro de su núcleo es simultánea.
No se exige que el segundo vértice tenga núcleo de 65 arcos en D.
-/
namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 3000000
variable {V : Type} (D : OGraph V)

def EleccionPar (U : Finset V) (b : ℤ) (v w : V) : Prop :=
  v ∈ U ∧ D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65 ∧
  (∀ z ∈ U, D.degIn U z = 10 → D.arcsIn (D.nonIn U v) ≤ D.arcsIn (D.nonIn U z)) ∧
  0 ≤ cuentaFila D U v ∧ dispersionRaiz D U v ≤ b ∧ 4 ≤ parejas22 D U v ∧
  DosDos D U v w ∧ camino D U v w = 0 ∧ camino D U w v = 0 ∧
  (D.outIn (D.nonIn U v) w).card = 3 ∧ (D.inIn (D.nonIn U v) w).card = 3 ∧
  (∀ z ∈ D.nonIn U v, D.degIn (D.nonIn U v) w ≤ D.degIn (D.nonIn U v) z)

/-- Todo compañero (2,2) de esta misma raíz es una elección válida. -/
theorem parDeFila (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) {v w : V} {b : ℤ}
    (hv : v ∈ U) (f : 0 ≤ cuentaFila D U v) (e : D.arcsIn (D.nonIn U v) = 65)
    (q : dispersionRaiz D U v ≤ b) (p : 4 ≤ parejas22 D U v)
    (r : DosDos D U v w) : EleccionPar D U b v w := by
  obtain ⟨hw,i,j⟩ := r
  have wu := D.nonIn_subset U v hw
  have low (z : V) (hz : z ∈ D.nonIn U v) : 6 ≤ D.degIn (D.nonIn U v) z := by
    have := reg v hv
    have := unionDegree D U hv
    have := unionDegree D _ hz
    have := c v hv z hz
    omega
  have el : ∀ z ∈ U, D.degIn U z = 10 → D.arcsIn (D.nonIn U v) ≤ D.arcsIn (D.nonIn U z) :=
    fun z hz _ => e.trans_le (m z hz)
  have := techoComun D hv hu reg c ht hn hw
  have := (salidaM D ht hn v).nn w
  have := (entradaM D ht hn v).nn w
  refine ⟨hv,reg v hv,e,el,f,q,p,⟨hw,i,j⟩,by omega,by omega,?_⟩
  have out : (D.outIn U v ∩ D.outIn U w).card + (D.outIn (D.nonIn U v) w).card ≤
      (D.outIn U w).card := by
    have d : Disjoint (D.outIn U v ∩ D.outIn U w) (D.outIn (D.nonIn U v) w) :=
      (D.disjoint_outIn_nonIn U v).mono (inter_subset_left) (D.outIn_subset _ _)
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset inter_subset_right (fun x hx =>
      mem_outIn.mpr ⟨D.nonIn_subset U v (mem_outIn.mp hx).1, (mem_outIn.mp hx).2⟩))
  have inn : (D.inIn U v ∩ D.inIn U w).card + (D.inIn (D.nonIn U v) w).card ≤
      (D.inIn U w).card := by
    have d : Disjoint (D.inIn U v ∩ D.inIn U w) (D.inIn (D.nonIn U v) w) :=
      (D.disjoint_inIn_nonIn U v).mono (inter_subset_left) (D.inIn_subset _ _)
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset inter_subset_right (fun x hx =>
      mem_inIn.mpr ⟨D.nonIn_subset U v (mem_inIn.mp hx).1, (mem_inIn.mp hx).2⟩))
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 wu
  have := low w hw
  have := D.degIn_eq (D.nonIn U v) w
  unfold sal at i
  unfold ent at j
  exact ⟨by omega,by omega,fun z hz => by have := low z hz; omega⟩

private theorem tomarPar (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) {v : V} {b : ℤ}
    (hv : v ∈ U) (f : 0 ≤ cuentaFila D U v) (e : D.arcsIn (D.nonIn U v) = 65)
    (q : dispersionRaiz D U v ≤ b) (p : 4 ≤ parejas22 D U v) :
    ∃ w, EleccionPar D U b v w := by
  have n : 0 < parejas22 D U v := by omega
  obtain ⟨w,hw⟩ := card_pos.mp n
  exact ⟨w,parDeFila D U ht hn hu reg c m hv f e q p (mem_filter.mp hw).2⟩

theorem parCuatro (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v w, EleccionPar D U 4 v w := by
  obtain ⟨v,hv,f,e,q,p⟩ := raizCuatro D U ht hn hu reg c m
  exact ⟨v,tomarPar D U ht hn hu reg c m hv f e q p⟩

/- Auxiliares locales del módulo Comun30 para retener el coste exacto de
los vecinos. No se modifican las fuentes ni los módulos de la fase anterior. -/
private def marca (i k : ℤ) : ℤ := if i=0 ∧ k=1 then 1 else 0
private def parDos (i j : ℤ) : ℤ := if i=2 ∧ j=2 then 1 else 0

private theorem costes (i j k l : ℤ) (a : 0 ≤ i) (b : 0 ≤ j) (c : 0 ≤ k) (d : 0 ≤ l)
    (e : 1 ≤ i+k) (f : 1 ≤ j+l) (g : i+j+k+l ≤ 4) :
    let F := i^2 + j^2 - k^2 - l^2 - (i-j)^2
    F ≤ 3*(i+j) - (k+l) - 4 + 2*(marca i k + marca j l) ∧
    F ≤ 2*(i+j) - (k+l) - 2 + marca i k + marca j l + 2*parDos i j ∧
    2*parDos i j + 2 ≤ 2*i+k+marca i k := by
  dsimp only
  have ric : i ≤ 3 := by omega
  have rjc : j ≤ 3 := by omega
  have rkc : k ≤ 3 := by omega
  have rlc : l ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases l <;> first | omega | decide

private theorem markSum {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hn : D.NoIndepIn U 6) (hs : S.card = 5) :
    (∑ w ∈ D.nonIn U v, marca (i w) (k w)) ≤ 5 ∧
    (∀ w ∈ D.nonIn U v, 1 ≤ i w + k w) := by
  let X := D.nonIn U v
  have hn := hn.mono (union_subset P.su (D.nonIn_subset U v))
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D P.si P.sd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (P.priv s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 5 := by
    rw [← castSumaM]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  constructor
  · have eq (w : V) (_ : w ∈ X) : marca (i w) (k w) = (g w : ℤ) := by
      have := P.eq w
      dsimp [marca,g,f]
      split_ifs <;> omega
    exact (sum_congr rfl eq).trans_le bound
  · intro w hw
    have pos : 1 ≤ D.degIn S w := by
      by_contra! h
      have ind : D.IsIndep (insert w S) := by
        apply isIndep_insert P.si
        intro a ha aw
        have u : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
        exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
      have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
      rw [card_insert_of_notMem (disjoint_right.mp P.sd hw), hs] at size
      omega
    rw [P.eq w]
    omega

private theorem cuentaLado {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hv : v ∈ U) (hs : S.card = 5)
    (s : (∑ w ∈ U, i w) = 25) :
    (∑ w ∈ D.nonIn U v, i w) = 20 ∧
    (∑ w ∈ D.nonIn U v, k w) + 20 = (D.between S (D.nonIn U v) : ℤ) := by
  have both := sum_congr (s₁:=D.nonIn U v) rfl (fun w _ => P.eq w)
  rw [sum_add_distrib,← castSumaM] at both
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  rw [parte D U hv i,P.diag,n0,hs] at s
  change _ + _ = (D.between S (D.nonIn U v) : ℤ) at both
  omega

theorem balanceCorto (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    {v : V} (hv : v ∈ U) :
    cuentaFila D U v + dispersionRaiz D U v + 10*(D.arcsIn (D.nonIn U v):ℤ) ≤ 654 := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨i,j,z⟩ := diagonal D U v a b
  obtain ⟨ia,ja,ka,la⟩ := suma25 D r hv
  obtain ⟨hx,ca,cb⟩ := corte30 D U ht hn hu reg hv
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨g1,pos1⟩ := markSum P hn a
  obtain ⟨g2,pos2⟩ := markSum Q hn b
  obtain ⟨i1,k1⟩ := cuentaLado P hv a ia
  obtain ⟨j1,l1⟩ := cuentaLado Q hv b ja
  have pt (w : V) (hw : w ∈ D.nonIn U v) := costes _ _ _ _
    (P.nn w).1 (Q.nn w).1 (P.nn w).2 (Q.nn w).2 (pos1 w hw) (pos2 w hw)
    (techoComun D hv hu reg c ht hn hw)
  have f1 := sum_le_sum (fun w hw => (pt w hw).1)
  have h4 : (∑ w ∈ D.nonIn U v, (sal D U v w - ent D U v w)^2) ≤
      (∑ w ∈ U, (sal D U v w - ent D U v w)^2) :=
    sum_le_sum_of_subset_of_nonneg (D.nonIn_subset U v) (fun _ _ _ => sq_nonneg _)
  have n := vecinosExactos D (U:=U) ht v
  rw [reg v hv] at n
  norm_num at n
  rw [parte D U hv,z] at ka la
  have di : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  rw [cuentaFila,parte D U hv (saldo D U v),di]
  simp only [saldo,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    zfactorM] at f1 n ⊢
  omega


/-- La paridad se deduce de la suma nula de las diez desviaciones. -/
theorem paridadDispersion (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V}
    (hv : v ∈ U) (e : D.arcsIn (D.nonIn U v) = 65) :
    Even (dispersionRaiz D U v) := by
  let f (z : V) := multiplicidadArco D U v z - 3
  have t (S : Finset V) : Even (∑ z ∈ S, ((f z)^2 + f z)) := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]; exact ⟨0, by simp⟩
    | @insert x S hx ih =>
      rw [sum_insert hx]
      have r : Even ((f x)^2 + f x) := by
        rw [show (f x)^2 + f x = f x * (f x + 1) by ring]
        exact Int.even_mul_succ_self _
      exact r.add ih
  have u := t (D.nbIn U v)
  have z : ∑ w ∈ D.nbIn U v, f w = 0 := desviacionesCero D U ht hn hu reg hv e
  rw [sum_add_distrib,z,add_zero] at u
  exact u

/-- La premisa externa solo se usa para eliminar la igualdad simultánea. -/
theorem parDosCon (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v))
    (h : ¬ (∀ v ∈ U, cuentaFila D U v = 0 ∧ D.arcsIn (D.nonIn U v) = 65 ∧
        dispersionRaiz D U v = 4)) :
    ∃ v w, EleccionPar D U 2 v w := by
  by_contra nada
  have eq (v : V) (hv : v ∈ U) (f : 0 ≤ cuentaFila D U v) :
      cuentaFila D U v = 0 ∧ D.arcsIn (D.nonIn U v) = 65 ∧ dispersionRaiz D U v = 4 := by
    have := m v hv
    have := balanceCorto D U ht hn hu reg c hv
    have := dispersionRaiz_nn D U v
    have e : D.arcsIn (D.nonIn U v) = 65 := by omega
    obtain ⟨k,hk⟩ := paridadDispersion D U ht hn hu reg hv e
    have := (filaComun D U ht hn hu reg c hv).2.1
    by_cases q : dispersionRaiz D U v ≤ 2
    · exact (nada ⟨v,tomarPar D U ht hn hu reg c m hv f e q (by omega)⟩).elim
    omega
  have np (v : V) (hv : v ∈ U) : cuentaFila D U v ≤ 0 := by
    by_contra! p
    have := (eq v hv p.le).1
    omega
  have all := (sum_eq_zero_iff_of_nonpos np).mp (cuentaFilaTotal D U)
  exact h (fun v hv => eq v hv (all v hv).ge)

end K63.Puro.Red31
#print axioms K63.Puro.Red31.parDeFila
#print axioms K63.Puro.Red31.parCuatro
#print axioms K63.Puro.Red31.balanceCorto
#print axioms K63.Puro.Red31.paridadDispersion
#print axioms K63.Puro.Red31.parDosCon
