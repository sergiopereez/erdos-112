import Comun30

/-!
En un grafo de orden 30 y grado regular diez cuyos núcleos tienen
al menos 65 arcos, se elige un mismo vértice con fila no negativa,
núcleo de 65 arcos y baja dispersión de multiplicidades. Bajo Cortas,
el mismo vértice tiene al menos cuatro parejas de perfil (2,2).

Se reproducen localmente los auxiliares privados de Perfil30 para
conservar el término exacto de los vecinos sin alterar ese módulo.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type} (D : OGraph V)

/-- Para dos vértices adyacentes, número de triángulos por su arco. -/
noncomputable def multiplicidadArco (U : Finset V) (v w : V) : ℤ :=
  camino D U v w + camino D U w v

/-- Suma de los cuadrados de las desviaciones de multiplicidad respecto de tres. -/
noncomputable def dispersionRaiz (U : Finset V) (v : V) : ℤ :=
  ∑ w ∈ D.nbIn U v, (multiplicidadArco D U v w - 3)^2

theorem dispersionRaiz_nn (U : Finset V) (v : V) : 0 ≤ dispersionRaiz D U v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem vecinosExactos {U : Finset V} (ht : ¬ D.HasTT) (v : V) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) + dispersionRaiz D U v =
      (D.degIn U v:ℤ)*9 - 6*((∑ w ∈ D.nbIn U v, camino D U v w) +
        (∑ w ∈ D.nbIn U v, camino D U w v)) := by
  have p (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w + (multiplicidadArco D U v w - 3)^2 =
        9 - 6*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    rw [saldo,i,j,multiplicidadArco]
    rcases h with h|h <;> rw [h] <;> ring
  have s := sum_congr rfl p
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,zfactorM,sum_add_distrib] at s
  exact s

private def resto30 (i : ℤ) := i^2 - 3*i + 2 - (if i=0 then (2:ℤ) else 0)

private def cargo30 (i j : ℤ) := resto30 i + resto30 j - (i-j)^2

private theorem punto30 (i k : ℤ) (n : ℕ) (hk : 0 ≤ k) (eq : i+k = n) (pos : 1 ≤ n) :
    i^2 - k^2 ≤ 3*i - k - 2 +
      2*((if n=1 then if i=0 then 1 else 0 else 0 : ℕ):ℤ) + resto30 i := by
  by_cases z : i = 0
  · subst i
    by_cases h : n = 1
    · have h' : k = 1 := by omega
      rw [h,h']
      decide
    simp [resto30,h]
    nlinarith only [mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ k+1 by omega)]
  have lo : k ≤ k^2 := by
    by_cases t : k = 0
    · rw [t]; decide
    · nlinarith only [mul_nonneg hk (show 0 ≤ k-1 by omega)]
  simp [resto30,z]
  linarith

private theorem lateral30 {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hn : D.NoIndepIn U 6)
    (hv : v ∈ U) (hs : S.card = 5) :
    let X := D.nonIn U v
    (∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤
      4*(∑ w ∈ U, i w) - (D.between S X:ℤ) - 2*(X.card:ℤ) - 10 +
        (∑ w ∈ X, resto30 (i w)) := by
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
  have both := sum_congr (s₁:=X) rfl (fun w _ => P.eq w)
  rw [sum_add_distrib,← castSumaM] at both
  change (∑ w ∈ X, i w) + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  have point (w : V) (hw : w ∈ X) :
      (i w)^2 - (k w)^2 ≤ 3*i w - k w - 2 + 2*(g w : ℤ) + resto30 (i w) := by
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
    exact punto30 _ _ _ (P.nn w).2 (P.eq w) pos
  have total := sum_le_sum point
  conv_rhs at total =>
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,zfactorM,
      sum_const,nsmul_eq_mul,zfactorM]
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  dsimp only [X] at total both bound
  dsimp only
  rw [parte D U hv i,P.diag,n0]
  omega

private theorem cargoLE {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (li : i ≤ 2) :
    cargo30 i j ≤ max 0 (j-2) ∧ (i+j ≤ 4 → cargo30 i j ≤ 0) := by
  have form : cargo30 i j = 2*i*j - 3*(i+j) + 4 -
      (if i=0 then 2 else 0) - (if j=0 then 2 else 0) := by
    unfold cargo30 resto30
    ring
  rw [form]
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with hi|hi|hi <;>
    rw [hi] <;> split_ifs <;> omega

private theorem cargoComm (i j : ℤ) : cargo30 i j = cargo30 j i := by
  unfold cargo30
  ring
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

private theorem pareja33 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 10)
    {y : V} (hy : y ∈ D.nonIn U v) (yi : 3 ≤ sal D U v y) (yj : 3 ≤ ent D U v y)
    {z : V} (hz : z ∈ D.nonIn U v) (ne : z ≠ y) :
    sal D U v z + ent D U v z ≤ 4 := by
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
private theorem excesoCast {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hs : S.card = 5) :
    let X := D.nonIn U v
    (∑ w ∈ X, ((D.degIn S w - 2:ℕ):ℤ)) + 2*(X.card:ℤ) ≤ (D.between S X:ℤ)+10 := by
  dsimp only
  rw [← castSumaM]
  exact_mod_cast excesoM D ht P.si P.sd (hn.mono (union_subset P.su (D.nonIn_subset U v))) hs

private theorem ambos30 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (d : D.degIn U v = 10)
    (a : (D.outIn U v).card = 5) (b : (D.inIn U v).card = 5) :
    let X := D.nonIn U v
    let C := (D.between (D.outIn U v) X:ℤ) + (D.between (D.inIn U v) X:ℤ)
    (∑ w ∈ X, cargo30 (sal D U v w) (ent D U v w)) ≤ max 4 (C-56) := by
  dsimp only
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  by_cases exc : ∃ y ∈ D.nonIn U v, 3 ≤ sal D U v y ∧ 3 ≤ ent D U v y
  · obtain ⟨y,hy,yi,yj⟩ := exc
    have py : cargo30 (sal D U v y) (ent D U v y) = 4 := by
      have := seisContactos D ht hn hu hv y hy
      have := (P.nn y).2
      have := (Q.nn y).2
      rw [show sal D U v y = 3 by omega,show ent D U v y = 3 by omega]
      decide
    have p (z : V) (hz : z ∈ D.nonIn U v) :
        cargo30 (sal D U v z) (ent D U v z) ≤ if z = y then 4 else 0 := by
      by_cases e : z = y
      · simp [e,py]
      rw [ite_eq_right e]
      have h := pareja33 D ht hn hu hv d hy yi yj hz e
      have i := (P.nn z).1
      have j := (Q.nn z).1
      by_cases low : sal D U v z ≤ 2
      · exact (cargoLE i j low).2 h
      rw [cargoComm]
      exact (cargoLE j i (by omega)).2 (by omega)
    have t := sum_le_sum p
    rw [sum_ite_eq',ite_eq_left hy] at t
    exact t.trans (le_max_left _ _)
  have p (w : V) (hw : w ∈ D.nonIn U v) :
      cargo30 (sal D U v w) (ent D U v w) ≤
        ((D.degIn (D.outIn U v) w - 2:ℕ):ℤ) + ((D.degIn (D.inIn U v) w - 2:ℕ):ℤ) := by
    have g : ¬(3 ≤ sal D U v w ∧ 3 ≤ ent D U v w) := fun h => exc ⟨w,hw,h⟩
    obtain ⟨i,k⟩ := P.nn w
    obtain ⟨j,l⟩ := Q.nn w
    have := P.eq w
    have := Q.eq w
    by_cases low : sal D U v w ≤ 2
    · have := (cargoLE i j low).1
      omega
    rw [cargoComm]
    have := (cargoLE j i (by omega)).1
    omega
  have t := sum_le_sum p
  rw [sum_add_distrib] at t
  have := excesoCast P ht hn a
  have := excesoCast Q ht hn b
  have := unionDegree D U hv
  apply le_trans _ (le_max_right _ _)
  omega

private theorem balanceRaiz (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U)
    (m : 65 ≤ D.arcsIn (D.nonIn U v)) :
    let F := cuentaFila D U v + dispersionRaiz D U v + 10*(D.arcsIn (D.nonIn U v):ℤ)
    F ≤ 658 ∧ (Cortas D U → F ≤ 654) := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨ia,ja,_,_⟩ := suma25 D r hv
  obtain ⟨hx,ca,cb⟩ := corte30 D U ht hn hu reg hv
  have d := reg v hv
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  have n1 := P.sumaN ht hn hv
  have n2 := Q.sumaN ht hn hv
  have za : gasto D U (D.outIn U v) = 0 := sum_eq_zero fun x h =>
    by simp [falta,reg x (P.su h)]
  have zb : gasto D U (D.inIn U v) = 0 := sum_eq_zero fun x h =>
    by simp [falta,reg x (Q.su h)]
  have di : saldo D U v v = 50 := by
    obtain ⟨i,j,k⟩ := diagonal D U v a b
    rw [saldo,i,j,k]
    rfl
  have h1 := lateral30 P hn hv a
  have h2 := lateral30 Q hn hv b
  have h3 := ambos30 D ht hn hu hv d a b
  have h4 : (∑ w ∈ D.nonIn U v, (sal D U v w - ent D U v w)^2) ≤
      (∑ w ∈ U, (sal D U v w - ent D U v w)^2) :=
    sum_le_sum_of_subset_of_nonneg (D.nonIn_subset U v) (fun _ _ _ => sq_nonneg _)
  have hc : Cortas D U →
      (∑ w ∈ D.nonIn U v, cargo30 (sal D U v w) (ent D U v w)) ≤ 0 := by
    intro c
    refine sum_nonpos fun w hw => ?_
    obtain ⟨i,k⟩ := P.nn w
    obtain ⟨j,l⟩ := Q.nn w
    have h := techoComun D hv hu reg c ht hn hw
    by_cases g : sal D U v w ≤ 2
    · exact (cargoLE i j g).2 (by omega)
    rw [cargoComm]
    exact (cargoLE j i (by omega)).2 (by omega)
  have n := vecinosExactos D (U:=U) ht v
  dsimp only
  rw [cuentaFila,parte D U hv (saldo D U v),di]
  simp only [saldo,cargo30,sum_add_distrib,sum_sub_distrib] at h1 h2 h3 hc n ⊢
  constructor
  · omega
  · intro c
    have := hc c
    omega

/-- Se conservan las dos cotas en una sola elección de raíz. -/
theorem raizComun (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v ∈ U, 0 ≤ cuentaFila D U v ∧ D.arcsIn (D.nonIn U v) = 65 ∧
      cuentaFila D U v + dispersionRaiz D U v ≤ 8 ∧
      (Cortas D U → cuentaFila D U v + dispersionRaiz D U v ≤ 4 ∧
        4 ≤ parejas22 D U v) := by
  have ex : ∃ v ∈ U, 0 ≤ cuentaFila D U v := by
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    have s := sum_lt_sum (fun y hy => (h y hy).le) ⟨x,hx,h x hx⟩
    rw [cuentaFilaTotal,sum_const_zero] at s
    omega
  obtain ⟨v,hv,f⟩ := ex
  have n := dispersionRaiz_nn D U v
  obtain ⟨h,hc⟩ := balanceRaiz D U ht hn hu reg hv (m v hv)
  have := m v hv
  refine ⟨v,hv,f,by omega,by omega,?_⟩
  intro c
  have := hc c
  have := (filaComun D U ht hn hu reg c hv).2.1
  omega

theorem raizOcho (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v ∈ U, 0 ≤ cuentaFila D U v ∧ D.arcsIn (D.nonIn U v) = 65 ∧
      dispersionRaiz D U v ≤ 8 := by
  obtain ⟨v,hv,f,e,t,_⟩ := raizComun D U ht hn hu reg m
  exact ⟨v,hv,f,e,by omega⟩

theorem raizCuatro (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v ∈ U, 0 ≤ cuentaFila D U v ∧ D.arcsIn (D.nonIn U v) = 65 ∧
      dispersionRaiz D U v ≤ 4 ∧ 4 ≤ parejas22 D U v := by
  obtain ⟨v,hv,f,e,_,t⟩ := raizComun D U ht hn hu reg m
  obtain ⟨q,p⟩ := t c
  exact ⟨v,hv,f,e,by omega,p⟩

/-- En un núcleo de tamaño 65 la multiplicidad media de los diez arcos
incidentes en la raíz es tres. -/
theorem desviacionesCero (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U)
    (e : D.arcsIn (D.nonIn U v) = 65) :
    (∑ w ∈ D.nbIn U v, (multiplicidadArco D U v w - 3)) = 0 := by
  obtain ⟨_,ca,cb⟩ := corte30 D U ht hn hu reg hv
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  have d := reg v hv
  have de := D.degIn_eq U v
  have n1 := P.sumaN ht hn hv
  have n2 := Q.sumaN ht hn hv
  have za : gasto D U (D.outIn U v) = 0 := sum_eq_zero fun x h =>
    by simp [falta,reg x (P.su h)]
  have zb : gasto D U (D.inIn U v) = 0 := sum_eq_zero fun x h =>
    by simp [falta,reg x (Q.su h)]
  unfold multiplicidadArco
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  change _ - (D.degIn U v:ℤ)*3 = 0
  omega

private theorem desviacionIndividual (S : Finset V) (f : V → ℤ)
    (zero : (∑ x ∈ S, f x) = 0) {w : V} (hw : w ∈ S) :
    (f w)^2 - f w ≤ ∑ x ∈ S, (f x)^2 := by
  have p (x : V) (_ : x ∈ S) : 0 ≤ (f x)^2 - f x := by
    by_cases h : f x ≤ 0
    · have := sq_nonneg (f x)
      omega
    nlinarith only [mul_nonneg (show 0 ≤ f x by omega) (show 0 ≤ f x-1 by omega)]
  have s := single_le_sum p hw
  rw [sum_sub_distrib,zero,sub_zero] at s
  exact s

/-- La desviación individual no llega a dos en valor absoluto si el
total de cuadrados no supera cuatro. -/
theorem entreDosCuatro (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U)
    (e : D.arcsIn (D.nonIn U v) = 65) (q : dispersionRaiz D U v ≤ 4)
    (w : V) (hw : w ∈ D.nbIn U v) :
    2 ≤ multiplicidadArco D U v w ∧ multiplicidadArco D U v w ≤ 4 := by
  let f (z : V) := multiplicidadArco D U v z - 3
  have s : (∑ z ∈ D.nbIn U v, f z) = 0 := desviacionesCero D U ht hn hu reg hv e
  have n : (∑ z ∈ D.nbIn U v, -f z) = 0 := by rw [sum_neg_distrib,s,neg_zero]
  have p := desviacionIndividual _ f s hw
  have r := desviacionIndividual _ _ n hw
  simp only [neg_sq,sub_neg_eq_add] at r
  change (∑ z ∈ D.nbIn U v, (f z)^2) ≤ 4 at q
  have lo : -1 ≤ f w := by
    by_contra! h
    nlinarith only [p,q,mul_nonneg (show 0 ≤ -f w-2 by omega) (show 0 ≤ -f w+3 by omega)]
  have hi : f w ≤ 1 := by
    by_contra! h
    nlinarith only [r,q,mul_nonneg (show 0 ≤ f w-2 by omega) (show 0 ≤ f w+3 by omega)]
  unfold f at lo hi
  omega

noncomputable def cantidadArcos (U : Finset V) (v : V) (m : ℤ) : ℕ :=
  ((D.nbIn U v).filter fun w => multiplicidadArco D U v w = m).card

/-- En la raíz de la rama Cortas hay igual número de arcos de multiplicidad
dos y cuatro, entre cero y dos de cada clase. Los demás tienen multiplicidad tres. -/
theorem perfilRaizCuatro (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v ∈ U, 0 ≤ cuentaFila D U v ∧ D.arcsIn (D.nonIn U v) = 65 ∧
      dispersionRaiz D U v ≤ 4 ∧ 4 ≤ parejas22 D U v ∧
      (∀ w ∈ D.nbIn U v, 2 ≤ multiplicidadArco D U v w ∧ multiplicidadArco D U v w ≤ 4) ∧
      cantidadArcos D U v 2 = cantidadArcos D U v 4 ∧ cantidadArcos D U v 2 ≤ 2 := by
  obtain ⟨v,hv,f,e,q,p⟩ := raizCuatro D U ht hn hu reg c m
  have b := entreDosCuatro D U ht hn hu reg hv e q
  refine ⟨v,hv,f,e,q,p,b,?_⟩
  have s := desviacionesCero D U ht hn hu reg hv e
  have pt (w : V) (hw : w ∈ D.nbIn U v) :
      let t := multiplicidadArco D U v w
      t-3 = (if t=4 then 1 else 0) - (if t=2 then 1 else 0) ∧
      (t-3)^2 = (if t=4 then 1 else 0) + (if t=2 then 1 else 0) := by
    obtain ⟨a,d⟩ := b w hw
    dsimp only
    interval_cases multiplicidadArco D U v w <;> decide
  have h1 := sum_congr rfl (fun w hw => (pt w hw).1)
  have h2 := sum_congr rfl (fun w hw => (pt w hw).2)
  rw [s,sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h1
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h2
  unfold cantidadArcos
  unfold dispersionRaiz at q
  omega




end K63.Puro.Red31
#print axioms K63.Puro.Red31.raizComun
#print axioms K63.Puro.Red31.raizOcho
#print axioms K63.Puro.Red31.raizCuatro
#print axioms K63.Puro.Red31.perfilRaizCuatro

