import Perfil149

/-!
En orden 30, el segundo momento de los semigrados y la suma de faltas
de los vecinos se controlan mejor en conjunto.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 2400000
variable {V : Type} (D : OGraph V)

private theorem permuta148 (U : Finset V) (f : V → V → ℤ) :
    (∑ v ∈ U, ∑ w ∈ U, ∑ z ∈ U, f v z * f w z) =
    (∑ z ∈ U, (∑ v ∈ U, f v z)^2) := by
  have swap (v : V) (_ : v ∈ U) :
      (∑ w ∈ U, ∑ z ∈ U, f v z * f w z) = ∑ z ∈ U, ∑ w ∈ U, f v z * f w z := sum_comm
  rw [sum_congr rfl swap,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have step (v : V) (_ : v ∈ U) :
      (∑ w ∈ U, f v z * f w z) = (∑ w ∈ U, f w z) * f v z := by
    rw [zfactorM,mul_comm]
  rw [sum_congr rfl step,zfactorM,pow_two]

private theorem dosMomentos (U : Finset V) :
    (∑ v ∈ U, comunesM D U v) = ∑ x ∈ U,
      (((D.inIn U x).card:ℤ)^2 + ((D.outIn U x).card:ℤ)^2) := by
  have card (S : Finset V) : (S.card:ℤ) = ∑ _x ∈ S, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have entrada (v : V) : (∑ w ∈ U, matriz D w v) = ((D.inIn U v).card:ℤ) := by
    rw [card,inIn,sum_filter]
    rfl
  have salida (v : V) : (∑ w ∈ U, matriz D v w) = ((D.outIn U v).card:ℤ) := by
    rw [card,outIn,sum_filter]
    rfl
  simp only [comunesM,sal_eq,ent_eq,sum_add_distrib]
  rw [permuta148 U (matriz D),permuta148 U (fun v w => matriz D w v)]
  simp_rw [entrada,salida]

private theorem gastosExactos (U : Finset V) :
    (∑ v ∈ U, (gasto D U (D.nbIn U v):ℤ)) =
    ∑ x ∈ U, (D.degIn U x:ℤ)*(falta D U x:ℤ) := by
  have c (x : V) (_ : x ∈ U) :
      (∑ v ∈ U, if D.Adj x v then falta D U x else 0) = D.degIn U x*falta D U x := by
    have e : U.filter (fun v => D.Adj x v) = D.nbIn U x := by
      ext v
      simp only [mem_filter,mem_nbIn,D.adj_comm x v]
    rw [← sum_filter,e,sum_const,smul_eq_mul]
    rfl
  rw [← castSumaM]
  unfold gasto nbIn
  simp only [sum_filter]
  rw [sum_comm,sum_congr rfl c,castSumaM]
  simp only [Nat.cast_mul]

theorem diezConSigno {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 10) :
    cuentaFila D U v ≤ -204 + 4*comunesM D U v - 8*(gasto D U U:ℤ) +
      15*(gasto D U (D.nbIn U v):ℤ) + 16*(66-(D.arcsIn (D.nonIn U v):ℤ)) := by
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
  rw [cuentaFila,parte D U hv (saldo D U v),di]
  unfold comunesM
  simp only [saldo,sum_add_distrib,sum_sub_distrib] at h1 h2 n ⊢
  omega



private theorem bajo148 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v ≤ 8) :
    cuentaFila D U v ≤ 2*comunesM D U v + 16 := by
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  have q (w : V) (hw : w ∈ U) (ne : w ≠ v) : sal D U v w + ent D U v w ≤ 4 := by
    by_cases ad : D.Adj w v
    · obtain ⟨i,j,_⟩ := ady D ht (mem_nbIn.mpr ⟨hw,ad⟩)
      omega
    have e : w ∈ D.nonIn U v := mem_nonIn.mpr ⟨hw,ne,ad⟩
    have := tope10 D ht hn hw
    have := unionDegree D U hv
    obtain ⟨_,_,_,_⟩ := local_bounds ht (hn.nonIn hv) forces_4_15 e
    have := D.degIn_eq (D.nonIn U v) w
    have := D.degIn_split U (show ¬ D.Adj v w from fun h => ad ((D.adj_comm w v).mpr h))
    have := P.eq w
    have := Q.eq w
    have := (P.nn w).2
    have := (Q.nn w).2
    omega
  have p (w : V) (hw : w ∈ U) :
      saldo D U v w - (sal D U v w - ent D U v w)^2 ≤
        2*(sal D U v w + ent D U v w) + if w = v then 16 else 0 := by
    have i := (P.nn w).1
    have j := (Q.nn w).1
    have n : 0 ≤ sal D U v w + ent D U v w := by omega
    unfold saldo
    split_ifs with h
    · subst w
      have l : sal D U v v + ent D U v v ≤ 8 := by
        rw [P.diag,Q.diag]
        rw [D.degIn_eq] at d
        omega
      nlinarith only [n,sq_nonneg (sal D U v v - ent D U v v), sq_nonneg (camino D U v v),
        mul_nonneg (show 0 ≤ 8 - (sal D U v v + ent D U v v) by omega)
        (show 0 ≤ 4 + (sal D U v v + ent D U v v) by omega)]
    have l := q w hw h
    nlinarith only [sq_nonneg (sal D U v w - ent D U v w), sq_nonneg (camino D U v w),
      sq_nonneg (camino D U w v),mul_nonneg (show 0 ≤ 4-(sal D U v w + ent D U v w) by omega) n]
  have s := sum_le_sum p
  rw [sum_sub_distrib,sum_add_distrib,zfactorM,sum_add_distrib,sum_ite_eq',ite_eq_left hv] at s
  exact s


private theorem auxConj (a b f : ℤ) (ha : a ≤ 5) (hb : b ≤ 5) (hf : a+b+f=10) :
    4*(a^2+b^2) + 15*((a+b)*f) + 22*(if a+b = 10 then 1 else 0) ≤ 222+77*f := by
  have lo : 2*(f-1+(if a+b=10 then (1:ℤ) else 0)) ≤ f*(f-1) := by
    split_ifs
    · rw [show f = 0 by omega]
      decide
    · by_cases h : f = 1
      · rw [h]; decide
      nlinarith only [mul_nonneg (show 0 ≤ f-2 by omega) (show 0 ≤ f-1 by omega)]
  have eq : f = 10-a-b := by omega
  rw [eq] at lo ⊢
  nlinarith only [lo, mul_nonneg (show 0 ≤ 5-a by omega) (show 0 ≤ 5-b by omega)]

theorem balanceConj (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    4*(∑ v ∈ U, comunesM D U v) + 15*(∑ v ∈ U, (gasto D U (D.nbIn U v):ℤ)) +
      22*((altos D U).card:ℤ) ≤ 6660 + 77*(gasto D U U:ℤ) := by
  have p (v : V) (hv : v ∈ U) :
      4*(((D.inIn U v).card:ℤ)^2+((D.outIn U v).card:ℤ)^2) +
      15*((D.degIn U v:ℤ)*(falta D U v:ℤ)) +
      22*(if D.degIn U v = 10 then 1 else 0) ≤ 222+77*(falta D U v:ℤ) := by
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
    have e : (D.degIn U v:ℤ) = ((D.inIn U v).card:ℤ) + ((D.outIn U v).card:ℤ) := by
      rw [D.degIn_eq]
      omega
    rw [show (if D.degIn U v = 10 then 1 else 0 : ℤ) =
       (if (D.degIn U v:ℤ) = 10 then 1 else 0) by split_ifs <;> omega,e]
    apply auxConj
    · omega
    · omega
    unfold falta
    omega
  have t := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,zfactorM,zfactorM,zfactorM,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at t
  conv_rhs at t => rw [sum_add_distrib,sum_const,nsmul_eq_mul,hu,zfactorM,← castSumaM]
  rw [dosMomentos,gastosExactos]
  unfold gasto altos
  exact t

noncomputable def extraNueve (U : Finset V) (v : V) : ℤ :=
  if D.degIn U v = 9 ∧ D.arcsIn U = 148 then (D.arcsIn (D.nonIn U v):ℤ)-67 else 0

private theorem extraNueveNN {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (v : V) (hv : v ∈ U) : 0 ≤ extraNueve D U v := by
  unfold extraNueve
  split_ifs with h
  · have := unionDegree D U hv
    have := extra20 D _ ht (hn.nonIn hv) (by omega)
    omega
  · exact le_rfl

/-- El déficit firmado cuenta un núcleo de 67 como una unidad negativa.
La cota depende además del número de altos. -/
theorem masaMixta (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    let H := altos D U
    let m := (gasto D U U:ℤ)
    120 + 72*m - 6*m^2 + 22*((H.card:ℤ)+m-30) +
      8*(∑ v ∈ U, extraNueve D U v) +
      5*(∑ v ∈ U, if D.degIn U v = 10 then 0 else (gasto D U (D.nbIn U v):ℤ)) ≤
      16*(∑ v ∈ H, (66-(D.arcsIn (D.nonIn U v):ℤ))) := by
  let m := (gasto D U U:ℤ)
  let A := -204-8*m
  let B := 69+6*m
  have tot := gastoTotal D ht hn hu
  have p (v : V) (hv : v ∈ U) :
      cuentaFila D U v + 8*extraNueve D U v + 5*(if D.degIn U v = 10 then 0 else (gasto D U (D.nbIn U v):ℤ)) ≤
        A + 4*comunesM D U v + B*(falta D U v:ℤ) +
        15*(gasto D U (D.nbIn U v):ℤ) +
        16*(if D.degIn U v = 10 then 66-(D.arcsIn (D.nonIn U v):ℤ) else 0) := by
    have d := tope10 D ht hn hv
    unfold extraNueve
    by_cases h : D.degIn U v = 10
    · have := diezConSigno D ht hn hu hv h
      rw [ite_eq_left h,ite_eq_left h,show falta D U v = 0 by unfold falta; omega]
      simp only [Nat.cast_zero,mul_zero]
      unfold A m
      split_ifs <;> omega
    rw [ite_eq_right h,ite_eq_right h]
    by_cases n : D.degIn U v = 9
    · obtain ⟨_,_⟩ := nuevePerfilPar D ht hn hu hv n
      rw [show falta D U v = 1 by unfold falta; omega]
      simp only [Nat.cast_one,mul_one]
      unfold A B m
      split_ifs <;> omega
    have zz := gastoPartes D hv
    unfold falta at zz
    have := bajo148 D ht hn hu hv (by omega)
    have := cotaPerfilM D ht hn v
    have mult : 2*m ≤ m*(falta D U v:ℤ) := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by unfold falta; omega) (by unfold m; omega)
    unfold A B
    rw [add_mul (69:ℤ),mul_assoc]
    unfold falta at mult ⊢
    unfold m at mult ⊢
    split_ifs <;> omega
  have s := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,cuentaFilaTotal,zfactorM,zfactorM] at s
  conv_rhs at s =>
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,hu,zfactorM,zfactorM,zfactorM,zfactorM,← castSumaM,← sum_filter]
  have b := balanceConj D U ht hn hu
  have g : (∑ v ∈ U, falta D U v) = gasto D U U := rfl
  rw [g] at s
  dsimp only [A,B,m] at s
  dsimp only [altos] at b ⊢
  norm_num only [Nat.cast_ofNat] at s
  linarith only [s,b]


/-- El coste de los cortes de los altos se suma sin descartar los centros
cuyo núcleo tiene menos de 66 arcos. -/
theorem masaCortes (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    let H := altos D U
    2*(∑ v ∈ H, D.arcsIn (D.nonIn U v)) + H.card*gasto D U U ≤
      H.card*134 + 9*gasto D U U := by
  have p (v : V) (hv : v ∈ altos D U) :
      2*D.arcsIn (D.nonIn U v) + gasto D U U ≤ 134 + gasto D U (D.nbIn U v) := by
    obtain ⟨vu,d⟩ := mem_filter.mp hv
    obtain ⟨_,_,_,_⟩ := gastoAlto D ht hn hu vu d
    have := gastoPartes D vu
    have z : falta D U v = 0 := by unfold falta; omega
    omega
  have s := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  simp only [two_mul,sum_add_distrib] at s
  dsimp only
  rw [two_mul]
  have g : (∑ v ∈ altos D U, gasto D U (D.nbIn U v)) ≤ 9*gasto D U U :=
    (sum_le_sum_of_subset (show altos D U ⊆ U from filter_subset _ _)).trans (gastoVecinos D U)
  omega



private theorem balanceFirmado (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    let H := altos D U
    let m := (gasto D U U:ℤ)
    120 + 72*m - 6*m^2 + 22*((H.card:ℤ)+m-30) + 8*(∑ v ∈ U, extraNueve D U v) ≤
      16*(∑ v ∈ H, (66-(D.arcsIn (D.nonIn U v):ℤ))) := by
  have p := masaMixta D U ht hn hu
  have s : 0 ≤ ∑ v ∈ U, if D.degIn U v = 10 then 0 else (gasto D U (D.nbIn U v):ℤ) :=
    sum_nonneg fun _ _ => by split_ifs <;> omega
  dsimp only at p ⊢
  omega

private theorem ciclos148 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 148) (h : ∀ v ∈ U, 9 ≤ D.degIn U v) :
    (3:ℤ) ∣ ((∑ v ∈ U, (D.arcsIn (D.nonIn U v):ℤ)) - 1516) := by
  have eq (v : V) (hv : v ∈ U) :
      (∑ w ∈ U, ∑ c ∈ U, vuelta D v w c) = (D.arcsIn (D.nonIn U v):ℤ) - 148
        + 10*(D.degIn U v:ℤ) - (gasto D U (D.nbIn U v):ℤ) := by
    have same : (∑ w ∈ U, ∑ c ∈ U, vuelta D v w c) =
        ∑ w ∈ D.nbIn U v, camino D U v w := by
      rw [nbIn,sum_filter]
      refine sum_congr rfl fun w _ => ?_
      unfold vuelta
      rw [zfactorM,← camino_eq]
      by_cases a : D.arc w v
      · have ad : D.Adj w v := Or.inl a
        simp [matriz,a,ad]
      by_cases b : D.arc v w
      · have h : Disjoint (D.outIn U v) (D.inIn U w) := by
          exact disjoint_left.mpr fun z u t =>
            ht ⟨v,z,w,(mem_outIn.mp u).2,(mem_inIn.mp t).2,b⟩
        simp [matriz,a,camino,disjoint_iff_inter_eq_empty.mp h]
      · simp [matriz,a,Adj,b]
    have P := salidaM D ht hn v
    have Q := entradaM D ht hn v
    have e := (cost D hv ht).1
    have s := gastoEq D ht hn _ Q.su
    have := P.sumaN ht hn hv
    have db : gasto D U (D.nbIn U v) = gasto D U (D.outIn U v) + gasto D U (D.inIn U v) :=
      splitNb D v (falta D U)
    have := D.degIn_eq U v
    omega
  have n (v : V) (hv : v ∈ U) :
      (D.degIn U v:ℤ)*(falta D U v:ℤ) = 9*(falta D U v:ℤ) := by
    have := h v hv
    have := tope10 D ht hn hv
    rcases show D.degIn U v = 9 ∨ D.degIn U v = 10 by omega with a|a <;>
      simp [falta,a]
  have z := gastoTotal D ht hn hu
  have gs := gastosExactos D U
  rw [sum_congr rfl n,zfactorM,← castSumaM] at gs
  have f : (∑ v ∈ U, falta D U v) = gasto D U U := rfl
  have d : (∑ v ∈ U, D.degIn U v) = 2*D.arcsIn U := D.between_self U
  have t := tripleVueltas D U
  rw [sum_congr rfl eq,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hu,zfactorM,← castSumaM,← castSumaM] at t
  rw [← castSumaM] at gs t ⊢
  omega

/-- El caso frontera de veinte pérdidas netas llevaría a 448 o 449
incidencias de triángulos, distintos de cualquier múltiplo de tres. -/
theorem neta148 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 148) :
    21 ≤ ∑ v ∈ altos D U, (66-(D.arcsIn (D.nonIn U v):ℤ)) := by
  by_contra! h
  have m : gasto D U U = 4 := by have := gastoTotal D ht hn hu; omega
  have a := altosSub D ht hn (Subset.refl U)
  have q := balanceFirmado D U ht hn hu
  dsimp only at q
  rw [m] at q
  norm_num only [Nat.cast_ofNat] at q
  have n := sum_nonneg (extraNueveNN D ht hn hu)
  have h26 : (altos D U).card = 26 := by omega
  have low (v : V) (hv : v ∈ U) : 9 ≤ D.degIn U v := by
    have p (x : V) (hx : x ∈ U) :
        1 ≤ (if D.degIn U x = 10 then 1 else 0) + falta D U x := by
      have := tope10 D ht hn hx
      unfold falta
      split_ifs <;> omega
    by_contra! z
    have j : 1 < (if D.degIn U v = 10 then 1 else 0) + falta D U v := by
      unfold falta
      split_ifs <;> omega
    have t := sum_lt_sum p ⟨v,hv,j⟩
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at t
    change U.card < (altos D U).card + gasto D U U at t
    omega
  have p (v : V) (hv : v ∈ U) :
      (D.arcsIn (D.nonIn U v):ℤ) =
      67 + extraNueve D U v - (if D.degIn U v = 10 then (1:ℤ) else 0)
        - (if D.degIn U v = 10 then 66-(D.arcsIn (D.nonIn U v):ℤ) else 0) := by
    have := low v hv
    have := tope10 D ht hn hv
    unfold extraNueve
    split_ifs <;> omega
  have k := sum_congr rfl p
  conv_rhs at k =>
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hu,
      ← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have := ciclos148 D U ht hn hu he low
  unfold altos at *
  omega

theorem neta149 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 149) :
    15 ≤ ∑ v ∈ altos D U, (66-(D.arcsIn (D.nonIn U v):ℤ)) := by
  have m : gasto D U U = 2 := by have := gastoTotal D ht hn hu; omega
  have a := altosSub D ht hn (Subset.refl U)
  have q := balanceFirmado D U ht hn hu
  dsimp only at q
  rw [m] at q
  norm_num only [Nat.cast_ofNat] at q
  have := sum_nonneg (extraNueveNN D ht hn hu)
  omega

private theorem sinSigno (U : Finset V) :
    (∑ v ∈ altos D U, (66-(D.arcsIn (D.nonIn U v):ℤ))) ≤
      (((∑ v ∈ U, perdida D U v):ℕ):ℤ) := by
  rw [altos,sum_filter,castSumaM]
  apply sum_le_sum
  intro v _
  unfold perdida
  split_ifs <;> omega

theorem veintiuno148 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 148) :
    21 ≤ ∑ v ∈ U, perdida D U v := by
  have := neta148 D U ht hn hu he
  have := sinSigno D U
  omega

theorem quince149 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U = 149) :
    15 ≤ ∑ v ∈ U, perdida D U v := by
  have := neta149 D U ht hn hu he
  have := sinSigno D U
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.neta148
#print axioms K63.Puro.Red31.neta149
#print axioms K63.Puro.Red31.quince149
#print axioms K63.Puro.Red31.masaCortes
#print axioms K63.Puro.Red31.masaMixta
#print axioms K63.Puro.Red31.veintiuno148





