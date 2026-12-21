import Perfil30

/-!
En orden 30, cada grado nueve contribuye un término de
compensación reducido. Se usa la unicidad del vecino común extremo.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type} (D : OGraph V)

private theorem paso9 (i j k l : ℤ) (n : ℕ) (nn : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l)
    (eq : i+k = n) (pos : 1 ≤ n) (q : i+j ≤ 5) :
    i^2+j^2-k^2-l^2-(i-j)^2 ≤ 2*i+3*j-2-k-l+
      2*((if n=1 then if i=0 then 1 else 0 else 0 : ℕ):ℤ) +
      2*(if i+j=5 then 1 else 0) := by
  obtain ⟨hi,hj,hk,hl⟩ := nn
  have sq (x : ℤ) (hx : 0 ≤ x) : x ≤ x^2 := by
    by_cases h : x=0
    · rw [h]; decide
    nlinarith only [mul_nonneg hx (show 0 ≤ x-1 by omega)]
  have ll := sq l hl
  have kk := sq k hk
  by_cases z : i = 0
  · subst i
    by_cases h : n = 1
    · have h' : k = 1 := by omega
      rw [h,h']
      norm_num
      split_ifs <;> nlinarith only [ll,hj]
    simp [h]
    have := mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ k+1 by omega)
    split_ifs <;> nlinarith only [ll,hj,this]
  have p : 2*i*j ≤ 2*i+3*j-2+2*(if i+j=5 then 1 else 0) := by
    rcases show i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with h|h|h|h|h <;>
      rw [h] <;> split_ifs <;> omega
  simp [z]
  split_ifs at p ⊢ <;> nlinarith only [ll,kk,p]

private theorem cruzado9 {D : OGraph V} {U A B : Finset V} {v : V} {i j k l : V → ℤ}
    (P : Terminos D U v A i k) (Q : Terminos D U v B j l)
    (hn : D.NoIndepIn U 6) (hv : v ∈ U) (hs : A.card = 5) (hb : B.card = 4)
    (hx : (D.nonIn U v).card = 20) (q : ∀ w ∈ D.nonIn U v, i w + j w ≤ 5)
    (ex : (∑ w ∈ D.nonIn U v, if i w+j w=5 then (1:ℤ) else 0) ≤ 1) :
    let X := D.nonIn U v
    (∑ w ∈ X, ((i w)^2+(j w)^2-(k w)^2-(l w)^2-(i w-j w)^2)) ≤
      2*(∑ w ∈ U, i w)+3*(∑ w ∈ U, j w)-50-
      (∑ w ∈ X, k w)-(∑ w ∈ X, l w) := by
  let X := D.nonIn U v
  have hn := hn.mono (union_subset P.su (D.nonIn_subset U v))
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn A w = 1 then f w else 0
  have cap (s : V) (h : s ∈ A) : (∑ w ∈ privados D A X s, f w) ≤ 1 := by
    have no := librePZ D P.si P.sd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (P.priv s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul A (fun s => ∑ w ∈ privados D A X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 5 := by
    rw [← castSumaM]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  have point (w : V) (hw : w ∈ X) :
      ((i w)^2+(j w)^2-(k w)^2-(l w)^2-(i w-j w)^2) ≤
        2*i w+3*j w-2-k w-l w+2*(g w:ℤ)+2*(if i w+j w=5 then 1 else 0) := by
    have pos : 1 ≤ D.degIn A w := by
      by_contra! h
      have ind : D.IsIndep (insert w A) := by
        apply isIndep_insert P.si
        intro a ha aw
        have u : a ∈ D.nbIn A w := mem_nbIn.mpr ⟨ha,aw⟩
        exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
      have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
      rw [card_insert_of_notMem (disjoint_right.mp P.sd hw), hs] at size
      omega
    exact paso9 _ _ _ _ _ ⟨(P.nn w).1,(Q.nn w).1,(P.nn w).2,(Q.nn w).2⟩
      (P.eq w) pos (q w hw)
  have total := sum_le_sum point
  conv_rhs at total =>
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
      sum_add_distrib,zfactorM,zfactorM,sum_const,nsmul_eq_mul,zfactorM,zfactorM]
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  have n1 : (∑ w ∈ D.nbIn U v, j w) = 0 := sum_eq_zero Q.n
  dsimp only [X] at total bound
  dsimp only
  rw [parte D U hv i,parte D U hv j,P.diag,n0,Q.diag,n1]
  omega
private theorem suma5P {S U : Finset V} (su : S ⊆ U)
    (R : V → V → Prop) (h : ∀ z ∈ S, (U.filter fun w => R w z).card ≤ 5) :
    (∑ w ∈ U, ((S ∩ U.filter (R w)).card:ℤ)) ≤ 5*(S.card:ℤ) := by
  have c (W : Finset V) : (W.card : ℤ) = ∑ _x ∈ W, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have e (w : V) : S ∩ U.filter (R w) = S.filter (R w) := by
    ext z
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  have d (z : V) (hz : z ∈ S) : (∑ w ∈ U, if R w z then (1:ℤ) else 0) ≤ 5 := by
    rw [← sum_filter,← c]
    exact_mod_cast h z hz
  have le := sum_le_sum d
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  simp only [e,c,sum_filter]
  rw [sum_comm]
  rw [← c]
  exact le

theorem cotaPerfilM {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) (v : V) :
    5*(D.degIn U v:ℤ) ≤ comunesM D U v + (gasto D U (D.nbIn U v):ℤ) := by
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  have db : gasto D U (D.nbIn U v) = gasto D U (D.outIn U v) + gasto D U (D.inIn U v) :=
    splitNb D v (falta D U)
  have a : (∑ w ∈ U, camino D U v w) ≤ 5*((D.outIn U v).card:ℤ) :=
    suma5P P.su (fun w z => D.arc z w) (fun z hz => (local_bounds ht hn forces_5_23 (P.su hz)).1)
  have b : (∑ w ∈ U, camino D U w v) ≤ 5*((D.inIn U v).card:ℤ) := by
    unfold camino
    simp_rw [inter_comm _ (D.inIn U v)]
    exact suma5P Q.su D.arc (fun z hz => (local_bounds ht hn forces_5_23 (Q.su hz)).2.1)
  have := P.suma ht hn
  have := Q.suma ht hn
  rw [D.degIn_eq,comunesM]
  omega

private theorem cinco9 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 9)
    (w : V) (hw : w ∈ D.nonIn U v) : sal D U v w + ent D U v w ≤ 5 := by
  obtain ⟨wu,_,e⟩ := mem_nonIn.mp hw
  have := tope10 D ht hn wu
  have := unionDegree D U hv
  obtain ⟨_,_,_,_⟩ := local_bounds ht (hn.nonIn hv) forces_4_15 hw
  have := D.degIn_eq (D.nonIn U v) w
  have := D.degIn_split U (show ¬ D.Adj v w from fun h => e ((D.adj_comm w v).mpr h))
  have := (salidaM D ht hn v).eq w
  have := (entradaM D ht hn v).eq w
  have := ((salidaM D ht hn v).nn w).2
  have := ((entradaM D ht hn v).nn w).2
  omega

private theorem catorce {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 14) (v : V) (hv : v ∈ U) : D.degIn U v = 6 := by
  have he := mejora14 D U ht hn hu
  have h (x : V) (hx : x ∈ U) : D.degIn U x ≤ 6 := (degIn_five_or_six ht hn hu hx).2.1
  by_contra hne
  have hi := sum_lt_sum h ⟨v,hv,lt_of_le_of_ne (h v hv) hne⟩
  change D.between U U < ∑ _ ∈ U, (6:ℕ) at hi
  rw [D.between_self,sum_const,smul_eq_mul,hu] at hi
  omega

private theorem topeComun (A Y Z : Finset V) (h : Disjoint Y Z) :
    ((A ∩ Y).card:ℤ) + ((A ∩ Z).card:ℤ) ≤ A.card := by
  have s : (A ∩ Y ∪ A ∩ Z) ⊆ A := union_subset inter_subset_left inter_subset_left
  have c := card_le_card s
  rw [card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)] at c
  omega

private theorem unico9 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 9)
    {y : V} (hy : y ∈ D.nonIn U v) (iy : sal D U v y + ent D U v y = 5)
    {z : V} (hz : z ∈ D.nonIn U v) (ne : z ≠ y) :
    sal D U v z + ent D U v z ≠ 5 := by
  by_cases ad : D.Adj z y
  · have os : Disjoint (D.outIn U y) (D.outIn U z) := by
      apply disjoint_left.mpr
      intro w wy wz
      have a := (mem_outIn.mp wy).2
      have b := (mem_outIn.mp wz).2
      rcases ad with ad|ad
      · exact ht ⟨z,y,w,ad,a,b⟩
      · exact ht ⟨y,z,w,ad,b,a⟩
    have es : Disjoint (D.inIn U y) (D.inIn U z) := by
      apply disjoint_left.mpr
      intro w wy wz
      have a := (mem_inIn.mp wy).2
      have b := (mem_inIn.mp wz).2
      rcases ad with ad|ad
      · exact ht ⟨w,z,y,b,ad,a⟩
      · exact ht ⟨w,y,z,a,ad,b⟩
    have := topeComun (D.outIn U v) _ _ os
    have := topeComun (D.inIn U v) _ _ es
    rw [D.degIn_eq] at d
    unfold sal ent at *
    omega
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  have t (w : V) (hw : w ∈ D.nonIn U v) :
      sal D U v w + ent D U v w + D.degIn (D.nonIn U v) w ≤ 10 := by
    obtain ⟨wu,_,e⟩ := mem_nonIn.mp hw
    have := tope10 D ht hn wu
    have := D.degIn_split U (show ¬ D.Adj v w from fun h => e ((D.adj_comm w v).mpr h))
    have := P.eq w
    have := Q.eq w
    have := (P.nn w).2
    have := (Q.nn w).2
    omega
  have h14 : (D.nonIn (D.nonIn U v) y).card = 14 := by
    have := unionDegree D U hv
    have := unionDegree D _ hy
    obtain ⟨_,_,_,_⟩ := local_bounds ht (hn.nonIn hv) forces_4_15 hy
    have := t y hy
    omega
  have h6 := catorce D ht ((hn.nonIn hv).nonIn hy) h14 z (mem_nonIn.mpr ⟨hz,ne,ad⟩)
  have h6' : D.degIn (D.nonIn (D.nonIn U v) y) z ≤ D.degIn (D.nonIn U v) z :=
    card_le_card (filter_subset_filter _ (D.nonIn_subset _ _))
  have := t z hz
  omega

private theorem sumaExc9 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 9) :
    (∑ w ∈ D.nonIn U v, if sal D U v w+ent D U v w=5 then (1:ℤ) else 0) ≤ 1 := by
  by_cases exc : ∃ y ∈ D.nonIn U v, sal D U v y + ent D U v y = 5
  · obtain ⟨y,hy,iy⟩ := exc
    have p (z : V) (hz : z ∈ D.nonIn U v) :
        (if sal D U v z + ent D U v z = 5 then (1:ℤ) else 0) = if z = y then 1 else 0 := by
      by_cases ne : z = y
      · simp [ne,iy]
      simp [ne,unico9 D ht hn hu hv d hy iy hz ne]
    rw [sum_congr rfl p,sum_ite_eq',ite_eq_left hy]
  push Not at exc
  rw [sum_eq_zero (fun w hw => ite_eq_right (exc w hw))]
  decide


/-- La mejor cota para los vértices de grado nueve usa los dos lados a la vez. -/
theorem nuevePerfilPar {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 9) :
    cuentaFila D U v ≤ -139 - 4*(149-(D.arcsIn U:ℤ)) + 4*comunesM D U v + 6*(gasto D U (D.nbIn U v):ℤ) ∧
    cuentaFila D U v + 8*((D.arcsIn (D.nonIn U v):ℤ)-67) ≤ -143 - 8*(148-(D.arcsIn U:ℤ)) +
      4*comunesM D U v + 10*(gasto D U (D.nbIn U v):ℤ) := by
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  have := D.degIn_eq U v
  have hx : (D.nonIn U v).card = 20 := by omega
  have den := extra20 D _ ht (hn.nonIn hv) hx
  obtain ⟨ca,cb⟩ := cost D hv ht
  have sa := gastoEq D ht hn _ P.su
  have sb := gastoEq D ht hn _ Q.su
  have db : gasto D U (D.nbIn U v) = gasto D U (D.outIn U v) + gasto D U (D.inIn U v) :=
    splitNb D v (falta D U)
  have size : ((D.outIn U v).card = 5 ∧ (D.inIn U v).card = 4) ∨
      ((D.outIn U v).card = 4 ∧ (D.inIn U v).card = 5) := by omega
  have n1 := P.sumaN ht hn hv
  have n2 := Q.sumaN ht hn hv
  have n := filasN D ht (U:=U) (v:=v) 1
  have m := filasN D ht (U:=U) (v:=v) 2
  rw [dv] at n m
  norm_num at n m
  have di : saldo D U v v = 41 := by
    rw [saldo,P.diag,Q.diag,P.z]
    rcases size with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rfl
  have e1 := P.suma ht hn
  have e2 := Q.suma ht hn
  rw [parte D U hv (camino D U v),P.z] at e1
  rw [parte D U hv (fun w => camino D U w v),Q.z] at e2
  have h1 := P.sum
  have h2 := Q.sum
  have nn : 0 ≤ ∑ w ∈ D.nbIn U v, (sal D U v w - ent D U v w)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have db2 : (sal D U v v - ent D U v v)^2 = 1 := by
    rw [P.diag,Q.diag]
    rcases size with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rfl
  have low := cotaPerfilM D ht hn v
  have ex := sumaExc9 D ht hn hu hv dv
  have pt := cinco9 D ht hn hu hv dv
  simp only [cuentaFila,parte D U hv (saldo D U v),di,
    parte D U hv (fun w => (sal D U v w - ent D U v w)^2),db2]
  unfold comunesM at low ⊢
  rcases size with ⟨a,b⟩|⟨a,b⟩
  · have cr := cruzado9 P Q hn hv a b hx pt ex
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at cr n m ⊢
    omega
  · have cr := cruzado9 Q P hn hv b a hx (fun w hw => by rw [add_comm]; exact pt w hw)
      (by simp_rw [add_comm (ent D U v _) (sal D U v _)]; exact ex)
    have sq (w : V) : (ent D U v w - sal D U v w)^2 = (sal D U v w - ent D U v w)^2 := by ring
    simp only [sq,sum_add_distrib,sum_sub_distrib] at cr
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at n m ⊢
    omega

theorem nuevePerfilAux {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 9) :
    cuentaFila D U v ≤ -139 - 4*(149-(D.arcsIn U:ℤ)) + 4*comunesM D U v + 6*(gasto D U (D.nbIn U v):ℤ) :=
  (nuevePerfilPar D ht hn hu hv dv).1

theorem nuevePerfil {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (he : D.arcsIn U ≤ 149) {v : V} (hv : v ∈ U) (dv : D.degIn U v = 9) :
    cuentaFila D U v ≤ -139 + 4*comunesM D U v + 6*(gasto D U (D.nbIn U v):ℤ) := by
  have := nuevePerfilAux D ht hn hu hv dv
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.nuevePerfilAux
#print axioms K63.Puro.Red31.nuevePerfil






