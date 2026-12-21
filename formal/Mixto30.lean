import CuentaMixta
import LadoMixto
import Momento149

/-!
En todo grafo de orden 30 de esta clase, el déficit acumulado por debajo de 66 arcos en los
núcleos de los altos es al menos ocho. Esto incluye los grados mixtos.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

noncomputable def perdida (U : Finset V) (v : V) : ℕ :=
  if D.degIn U v = 10 then 66 - D.arcsIn (D.nonIn U v) else 0

noncomputable def cuentaFila (U : Finset V) (v : V) : ℤ :=
  (∑ w ∈ U, saldo D U v w) - (∑ w ∈ U, (sal D U v w - ent D U v w)^2)

theorem cuentaFilaTotal (U : Finset V) : (∑ v ∈ U, cuentaFila D U v) = 0 := by
  unfold cuentaFila
  rw [sum_sub_distrib,cuarto,sub_self]

theorem diezAjustado {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 10) :
    cuentaFila D U v ≤ -204 + 4*comunesM D U v - 8*(gasto D U U:ℤ) +
      15*(gasto D U (D.nbIn U v):ℤ) + 16*(perdida D U v:ℤ) := by
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  have := D.degIn_eq U v
  have a : (D.outIn U v).card = 5 := by omega
  have b : (D.inIn U v).card = 5 := by omega
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨hx,ac,bc,c⟩ := gastoAlto D ht hn hu hv d
  have df := gastoPartes D hv
  have z : falta D U v = 0 := by unfold falta; omega
  have db : gasto D U (D.nbIn U v) = gasto D U (D.outIn U v) + gasto D U (D.inIn U v) :=
    splitNb D v (falta D U)
  have n1 := P.sumaN ht hn hv
  have n2 := Q.sumaN ht hn hv
  have di : saldo D U v v = 50 := by
    obtain ⟨i,j,k⟩ := diagonal D U v a b
    rw [saldo,i,j,k]
    rfl
  have h1 := P.ajuste ht hn hv a (ent D U v) (fun w hw => by
    have := seisContactos D ht hn hu hv w hw
    have := (Q.nn w).2
    omega)
  have h2 := Q.ajuste ht hn hv b (sal D U v) (fun w hw => by
    have := seisContactos D ht hn hu hv w hw
    have := (P.nn w).2
    omega)
  have sq (w : V) : (ent D U v w - sal D U v w)^2 = (sal D U v w - ent D U v w)^2 := by ring
  simp only [sq] at h2
  have n := vecinos30 D ht d
  rw [cuentaFila,parte D U hv (saldo D U v),di,perdida,ite_eq_left d]
  unfold comunesM
  simp only [saldo,sum_add_distrib,sum_sub_distrib] at h1 h2 n ⊢
  omega

theorem nueveAjustado {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 9) :
    cuentaFila D U v ≤ -90 + 4*comunesM D U v + 7*(gasto D U (D.nbIn U v):ℤ) := by
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  have := D.degIn_eq U v
  have hx : (D.nonIn U v).card = 20 := by omega
  have den := extra20 D _ ht (hn.nonIn hv) hx
  have tot := gastoTotal D ht hn hu
  obtain ⟨ca,cb⟩ := cost D hv ht
  have sa := gastoEq D ht hn _ P.su
  have sb := gastoEq D ht hn _ Q.su
  have df := gastoPartes D hv
  have z : falta D U v = 1 := by unfold falta; omega
  have db : gasto D U (D.nbIn U v) = gasto D U (D.outIn U v) + gasto D U (D.inIn U v) :=
    splitNb D v (falta D U)
  have size : ((D.outIn U v).card = 5 ∧ (D.inIn U v).card = 4) ∨
      ((D.outIn U v).card = 4 ∧ (D.inIn U v).card = 5) := by omega
  have n1 := P.sumaN ht hn hv
  have n2 := Q.sumaN ht hn hv
  have n := filasN D ht (U:=U) (v:=v) 1
  rw [dv] at n
  norm_num at n
  have di : saldo D U v v = 41 := by
    rw [saldo,P.diag,Q.diag,P.z]
    rcases size with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rfl
  have nn : 0 ≤ ∑ w ∈ U, (sal D U v w - ent D U v w)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [cuentaFila,parte D U hv (saldo D U v),di]
  unfold comunesM
  rcases size with ⟨a,b⟩|⟨a,b⟩
  · have h1 := P.ajuste ht hn hv a (ent D U v) (fun w hw => by
      have := seisContactos D ht hn hu hv w hw
      have := (Q.nn w).2
      omega)
    have h2 := Q.cuatroX hv b
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at h1 h2 n ⊢
    omega
  · have h1 := Q.ajuste ht hn hv b (sal D U v) (fun w hw => by
      have := seisContactos D ht hn hu hv w hw
      have := (P.nn w).2
      omega)
    have sq (w : V) : (ent D U v w - sal D U v w)^2 = (sal D U v w - ent D U v w)^2 := by ring
    simp only [sq] at h1
    have h2 := P.cuatroX hv a
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at h1 h2 n ⊢
    omega

theorem filaAjustada {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (m : gasto D U U ≤ 2) {v : V} (hv : v ∈ U) :
    cuentaFila D U v ≤ (-204 - 8*(gasto D U U:ℤ)) + 4*comunesM D U v +
      130*(falta D U v:ℤ) + 15*(gasto D U (D.nbIn U v):ℤ) + 16*(perdida D U v:ℤ) := by
  by_cases d : D.degIn U v = 10
  · have := diezAjustado D ht hn hu hv d
    omega
  by_cases d9 : D.degIn U v = 9
  · have := nueveAjustado D ht hn hu hv d9
    unfold falta
    omega
  obtain ⟨ha,hb,_⟩ := local_bounds ht hn forces_5_23 hv
  have p := salidaM D ht hn v
  have q := entradaM D ht hn v
  have e := D.degIn_eq U v
  have point (w : V) (_ : w ∈ U) :
      saldo D U v w ≤ 5*sal D U v w + 5*ent D U v w := by
    have bound (S : Finset V) (i k : V → ℤ) (P : Terminos D U v S i k) (s : S.card ≤ 5) :
        (i w)^2 - (k w)^2 ≤ 5*i w := by
      have e := P.eq w
      have n := P.nn w
      have size : D.degIn S w ≤ S.card := card_le_card (filter_subset _ _)
      have h : i w ≤ 5 := by omega
      nlinarith only [mul_le_mul_of_nonneg_right h n.1,sq_nonneg (k w)]
    have := bound _ _ _ p ha
    have := bound _ _ _ q hb
    unfold saldo
    omega
  have t := sum_le_sum point
  rw [sum_add_distrib,zfactorM,zfactorM] at t
  have := p.sum
  have := q.sum
  have nn : 0 ≤ ∑ w ∈ U, (sal D U v w - ent D U v w)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold falta comunesM cuentaFila
  omega

theorem pesoAltos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (m : gasto D U U ≤ 2) :
    8 ≤ (∑ v ∈ U, perdida D U v) ∧ (D.arcsIn U = 149 → 9 ≤ ∑ v ∈ U, perdida D U v) := by
  have tot := gastoTotal D ht hn hu
  have c : (∑ v ∈ U, comunesM D U v) + 9*(gasto D U U:ℤ) ≤ 1500 := by
    by_cases h : D.arcsIn U = 149
    · have := comunes149 D U ht hn hu h
      omega
    have point (v : V) (_ : v ∈ U) : comunesM D U v ≤ 50 := by
      have p := (salidaM D ht hn v).sum
      have q := (entradaM D ht hn v).sum
      have u : (D.outIn U v).card ≤ 5 :=
        Nat.lt_succ_iff.mp (hn.card_lt (D.outIn_subset U v) (isIndep_outIn ht U v))
      have z : (D.inIn U v).card ≤ 5 :=
        Nat.lt_succ_iff.mp (hn.card_lt (D.inIn_subset U v) (isIndep_inIn ht U v))
      unfold comunesM
      omega
    have := sum_le_sum point
    rw [sum_const,nsmul_eq_mul,hu] at this
    omega
  have total := sum_le_sum (fun _ hv => filaAjustada D ht hn hu m hv)
  rw [cuentaFilaTotal,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,hu,zfactorM,zfactorM,zfactorM,zfactorM,
      ← castSumaM,← castSumaM,← castSumaM] at total
  have h := gastoVecinos D U
  have g : (∑ v ∈ U, falta D U v) = gasto D U U := rfl
  omega

theorem ochoTotal (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) : 8 ≤ ∑ v ∈ U, perdida D U v := by
  have e := gastoTotal D ht hn hu
  by_cases h : D.arcsIn U ≤ 146
  · have p (v : V) (_ : v ∈ U) :
        (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64 then 2 else 0) ≤ perdida D U v := by
      unfold perdida
      split_ifs <;> omega
    have k := sum_le_sum p
    rw [← sum_filter,sum_const,smul_eq_mul] at k
    change (cortos D U 64).card * 2 ≤ _ at k
    have := muchos64 D U ht hn hu h
    omega
  by_cases h2 : D.arcsIn U ≤ 148
  · have p (v : V) (_ : v ∈ U) :
        (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 65 then 1 else 0) ≤ perdida D U v := by
      unfold perdida
      split_ifs <;> omega
    have k := sum_le_sum p
    rw [← card_filter] at k
    change (cortos D U 65).card ≤ _ at k
    exact ((muchos65 D U ht hn hu h2).2 (by omega)).trans k
  exact (pesoAltos D U ht hn hu (by omega)).1

/-- Algún alto tiene a lo sumo 64 arcos en el núcleo o al menos ocho
altos tienen exactamente 65 arcos en el núcleo. -/
theorem ocho65 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    (∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64) ∨
    8 ≤ (U.filter fun v => D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65).card := by
  by_cases h : ∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64
  · exact Or.inl h
  right
  push Not at h
  have p (v : V) (hv : v ∈ U) : perdida D U v =
      (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65 then 1 else 0) := by
    have := h v hv
    unfold perdida
    split_ifs <;> omega
  have k := ochoTotal D U ht hn hu
  rw [sum_congr rfl p,← card_filter] at k
  exact k

/-- En orden 30 algún vértice de grado diez tiene un núcleo de orden
19 con a lo sumo 65 arcos. No se exige regularidad. -/
theorem mixto30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    ∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 65 := by
  rcases ocho65 D U ht hn hu with ⟨v,hv,d,e⟩|h
  · exact ⟨v,hv,d,by omega⟩
  · obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) h)
    obtain ⟨vu,d,e⟩ := mem_filter.mp hv
    exact ⟨v,vu,d,by omega⟩

end K63.Puro.Red31

#print axioms K63.Puro.Red31.pesoAltos
#print axioms K63.Puro.Red31.ochoTotal
#print axioms K63.Puro.Red31.ocho65
#print axioms K63.Puro.Red31.mixto30
