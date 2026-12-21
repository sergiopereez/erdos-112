import Nueve30
import Mathlib.Tactic.IntervalCases

/-!
En el caso regular sin intersecciones de trece no vecinos comunes,
localizamos parejas con dos sucesores y dos predecesores comunes.
-/
namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 3600000
variable {V : Type} (D : OGraph V)

def Cortas (U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ w ∈ D.nonIn U v, (D.nonIn (D.nonIn U v) w).card ≤ 12

def DosDos (U : Finset V) (v w : V) : Prop :=
  w ∈ D.nonIn U v ∧ sal D U v w = 2 ∧ ent D U v w = 2

noncomputable def parejas22 (U : Finset V) (v : V) : ℕ :=
  (U.filter fun w => DosDos D U v w).card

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

theorem techoComun {U : Finset V} {v : V} (hv : v ∈ U) (hu : U.card = 30)
    (reg : ∀ x ∈ U, D.degIn U x = 10) (c : Cortas D U) (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 6) {w : V} (hw : w ∈ D.nonIn U v) :
    sal D U v w + ent D U v w + camino D U v w + camino D U w v ≤ 4 := by
  obtain ⟨wu,_,e⟩ := mem_nonIn.mp hw
  have := reg v hv
  have := reg w wu
  have := unionDegree D U hv
  have := unionDegree D _ hw
  have := c v hv w hw
  have := D.degIn_split U (show ¬ D.Adj v w from fun h => e ((D.adj_comm w v).mpr h))
  have := (salidaM D ht hn v).eq w
  have := (entradaM D ht hn v).eq w
  omega

private theorem cuentaMarca (U : Finset V) (v : V) :
    (∑ w ∈ D.nonIn U v, parDos (sal D U v w) (ent D U v w)) = (parejas22 D U v : ℤ) := by
  have eq : ((D.nonIn U v).filter fun w => sal D U v w = 2 ∧ ent D U v w = 2) =
      U.filter fun w => DosDos D U v w := by
    ext w
    rw [mem_filter,mem_filter,DosDos]
    have := D.nonIn_subset U v
    exact ⟨fun h => ⟨this h.1,h⟩,fun h => h.2⟩
  simp only [parDos,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,parejas22]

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

theorem filaComun (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    {v : V} (hv : v ∈ U) :
    let e := (D.arcsIn (D.nonIn U v) : ℤ)
    cuentaFila D U v + 12*e ≤ 784 ∧
    cuentaFila D U v + 12*e ≤ 772 + 2*(parejas22 D U v:ℤ) ∧
    2*(parejas22 D U v:ℤ) + e ≤ 82 := by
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
  have f2 := sum_le_sum (fun w hw => (pt w hw).2.1)
  have f3 := sum_le_sum (fun w hw => (pt w hw).2.2)
  have h4 : (∑ w ∈ D.nonIn U v, (sal D U v w - ent D U v w)^2) ≤
      (∑ w ∈ U, (sal D U v w - ent D U v w)^2) :=
    sum_le_sum_of_subset_of_nonneg (D.nonIn_subset U v) (fun _ _ _ => sq_nonneg _)
  have n := filasN D ht (v:=v) (U:=U) 3
  rw [reg v hv] at n
  norm_num at n
  rw [parte D U hv,z] at ka la
  have di : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  dsimp only
  rw [cuentaFila,parte D U hv (saldo D U v),di]
  simp only [saldo,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    zfactorM,cuentaMarca] at f1 f2 f3 n ⊢
  omega

theorem techo1959 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U) :
    (∑ v ∈ U, D.arcsIn (D.nonIn U v)) ≤ 1959 ∧
    6*(∑ v ∈ U, D.arcsIn (D.nonIn U v)) ≤ 11580 + ∑ v ∈ U, parejas22 D U v := by
  have p := sum_le_sum (fun v hv => (filaComun D U ht hn hu reg c (v:=v) hv).1)
  have q := sum_le_sum (fun v hv => (filaComun D U ht hn hu reg c (v:=v) hv).2.1)
  simp only [sum_add_distrib,cuentaFilaTotal,zfactorM,← castSumaM,sum_const,
    nsmul_eq_mul,hu] at p q
  have := modTres30 D U ht hn hu reg
  omega

theorem veintiuno65 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    21 ≤ (U.filter fun v => D.arcsIn (D.nonIn U v) = 65).card ∧
    120 ≤ ∑ v ∈ U, parejas22 D U v := by
  have p (v : V) (hv : v ∈ U) :
      66 ≤ (if D.arcsIn (D.nonIn U v) = 65 then 1 else 0) + D.arcsIn (D.nonIn U v) := by
    have := m v hv
    split_ifs <;> omega
  have h := sum_le_sum p
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hu] at h
  have s := sum_le_sum m
  rw [sum_const,smul_eq_mul,hu] at s
  have := techo1959 D U ht hn hu reg c
  omega

theorem invDosDos {U : Finset V} {v w : V} (hv : v ∈ U) (p : DosDos D U v w) :
    DosDos D U w v := by
  obtain ⟨hw,x,y⟩ := p
  obtain ⟨_,ne,na⟩ := mem_nonIn.mp hw
  refine ⟨mem_nonIn.mpr ⟨hv,ne.symm,fun h => na ((D.adj_comm _ _).mp h)⟩,?_,?_⟩
  · rw [sal,inter_comm]; exact x
  · rw [ent,inter_comm]; exact y

noncomputable def enlaces65 (U : Finset V) (v : V) : ℕ :=
  (U.filter fun w => DosDos D U v w ∧ D.arcsIn (D.nonIn U v) = 65 ∧
      D.arcsIn (D.nonIn U w) = 65).card

private noncomputable def malExt (U : Finset V) (v w : V) : ℕ :=
  if D.arcsIn (D.nonIn U v) = 65 then 0 else if DosDos D U v w then 1 else 0

/-- Al menos quince parejas no ordenadas tienen ambos núcleos de tamaño 65. -/
theorem treintaEnlaces (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    30 ≤ ∑ v ∈ U, enlaces65 D U v := by
  have line (v : V) (hv : v ∈ U) :
      parejas22 D U v ≤ enlaces65 D U v +
        (∑ w ∈ U, malExt D U v w) + ∑ w ∈ U, malExt D U w v := by
    have pt (w : V) (_ : w ∈ U) :
        (if DosDos D U v w then 1 else 0 : ℕ) ≤
        (if DosDos D U v w ∧ D.arcsIn (D.nonIn U v) = 65 ∧ D.arcsIn (D.nonIn U w) = 65
          then 1 else 0 : ℕ) + malExt D U v w + malExt D U w v := by
      by_cases p : DosDos D U v w
      · have q := invDosDos D hv p
        simp only [p,q,malExt,ite_true,true_and]
        by_cases ev : D.arcsIn (D.nonIn U v) = 65 <;> by_cases ew : D.arcsIn (D.nonIn U w) = 65 <;> simp [ev,ew]
      simp only [p,ite_false,Nat.zero_le]
    have s := sum_le_sum pt
    rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter] at s
    exact s
  have cap (v : V) (hv : v ∈ U) :
      (∑ w ∈ U, malExt D U v w) + 520 ≤ 8*D.arcsIn (D.nonIn U v) := by
    have := (filaComun D U ht hn hu reg c hv).2.2
    have := m v hv
    by_cases h : D.arcsIn (D.nonIn U v) = 65
    · simp [malExt,h]
    simp only [malExt,ite_eq_right h,← card_filter]
    unfold parejas22 at *
    omega
  have a := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f:=fun v w => malExt D U w v)] at a
  have b := sum_le_sum cap
  have times (S : Finset V) :
      ∑ v ∈ S, 8*D.arcsIn (D.nonIn U v) = 8*∑ v ∈ S, D.arcsIn (D.nonIn U v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih => rw [sum_insert hx,sum_insert hx, Nat.mul_add,ih]
  rw [sum_add_distrib,sum_const,smul_eq_mul,hu,times] at b
  have := techo1959 D U ht hn hu reg c
  omega

theorem dosExtremos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (m : ∀ v ∈ U, 65 ≤ D.arcsIn (D.nonIn U v)) :
    ∃ v ∈ U, ∃ w ∈ D.nonIn U v, D.arcsIn (D.nonIn U v) = 65 ∧
      D.arcsIn (D.nonIn U w) = 65 ∧ sal D U v w = 2 ∧ ent D U v w = 2 ∧
      camino D U v w = 0 ∧ camino D U w v = 0 ∧
      (D.nonIn (D.nonIn U v) w).card = 12 := by
  have n := treintaEnlaces D U ht hn hu reg c m
  have ex : ∃ v ∈ U, 0 < enlaces65 D U v := by
    by_contra! h
    have := sum_le_sum h
    rw [sum_const_zero] at this
    omega
  obtain ⟨v,hv,s⟩ := ex
  obtain ⟨w,hw⟩ := card_pos.mp s
  obtain ⟨wu,⟨wx,i,j⟩,ev,ew⟩ := mem_filter.mp hw
  refine ⟨v,hv,w,wx,ev,ew,i,j,?_⟩
  have := techoComun D hv hu reg c ht hn wx
  have := (salidaM D ht hn v).nn w
  have := (entradaM D ht hn v).nn w
  have := (salidaM D ht hn v).eq w
  have := (entradaM D ht hn v).eq w
  have := reg v hv
  have := reg w wu
  have := unionDegree D U hv
  have := unionDegree D _ wx
  have := D.degIn_split U (show ¬ D.Adj v w from fun h =>
    (mem_nonIn.mp wx).2.2 ((D.adj_comm w v).mpr h))
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.filaComun
#print axioms K63.Puro.Red31.techo1959
#print axioms K63.Puro.Red31.veintiuno65
#print axioms K63.Puro.Red31.treintaEnlaces
#print axioms K63.Puro.Red31.dosExtremos
