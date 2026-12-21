import Ciclos41
import Fijos30

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type} (D : OGraph V)
theorem modTres30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) :
    3 ∣ (∑ v ∈ U, D.arcsIn (D.nonIn U v)) := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  have eq (v : V) (hv : v ∈ U) :
      (∑ w ∈ U, ∑ c ∈ U, vuelta D v w c) = (D.arcsIn (D.nonIn U v):ℤ) - 50 := by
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
    obtain ⟨i,j⟩ := r v hv
    obtain ⟨s,_,k⟩ := diagonal D U v i j
    obtain ⟨a,_,c,_⟩ := suma25 D r hv
    have no : (∑ w ∈ D.nbIn U v, sal D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).1
    rw [parte D U hv,s,no] at a
    rw [parte D U hv,k] at c
    have e (w : V) (_ : w ∈ D.nonIn U v) :
        sal D U v w + camino D U v w = D.degIn (D.outIn U v) w :=
      deg_subset D (D.outIn_subset U v) w
    have q := sum_congr rfl e
    rw [sum_add_distrib,← castSumaM] at q
    change _ = (D.between (D.outIn U v) (D.nonIn U v):ℤ) at q
    have := (corte30 D U ht hn hu reg hv).2.1
    omega
  have t := tripleVueltas D U
  rw [sum_congr rfl eq,sum_sub_distrib,← castSumaM,sum_const,nsmul_eq_mul,hu] at t
  omega

theorem regular1971 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) :
    (∑ v ∈ U, D.arcsIn (D.nonIn U v)) ≤ 1971 := by
  have rr (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  have cost0 : gasto D U U = 0 := by
    exact sum_eq_zero fun x hx => by simp [falta,reg x hx]
  have p (v : V) (hv : v ∈ U) :
      cuentaFila D U v + 16*(D.arcsIn (D.nonIn U v):ℤ) ≤ 1052 := by
    by_cases sat : 66 ≤ D.arcsIn (D.nonIn U v)
    · have h := regularFila30 D U ht hn hu reg hv sat
      have nn : 0 ≤ ∑ w ∈ U, (sal D U v w - ent D U v w)^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      unfold cuentaFila
      omega
    have h := diezAjustado D ht hn hu hv (reg v hv)
    have cap : gasto D U (D.nbIn U v) ≤ gasto D U U := gastoSub D (filter_subset _ _)
    obtain ⟨s,t,_,_⟩ := suma25 D rr hv
    rw [comunesM,perdida,ite_eq_left (reg v hv)] at h
    omega
  have s := sum_le_sum p
  rw [sum_add_distrib,cuentaFilaTotal,zfactorM,← castSumaM,sum_const,nsmul_eq_mul,hu] at s
  have := modTres30 D U ht hn hu reg
  omega

theorem nueveRegular (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (e : D.arcsIn U = 150) :
    9 ≤ ∑ v ∈ U, perdida D U v := by
  have g : gasto D U U = 0 := by have := gastoTotal D ht hn hu; omega
  have reg (v : V) (hv : v ∈ U) : D.degIn U v = 10 := by
    have h : falta D U v ≤ gasto D U U := single_le_sum (fun _ _ => Nat.zero_le _) hv
    have := tope10 D ht hn hv
    unfold falta at h
    omega
  have q (v : V) (hv : v ∈ U) : 66 ≤ perdida D U v + D.arcsIn (D.nonIn U v) := by
    rw [perdida,ite_eq_left (reg v hv)]
    omega
  have s := sum_le_sum q
  rw [sum_add_distrib,sum_const,smul_eq_mul,hu] at s
  have := regular1971 D U ht hn hu reg
  omega

/-- La igualdad aparente con ocho núcleos cortos en el caso 148 dejaría
cuatro vértices independientes aislados de todos los cortos. -/
theorem nueve148 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (e : D.arcsIn U = 148) :
    9 ≤ (cortos D U 65).card := by
  by_contra! h
  let C := cortos D U 65
  let H := altos D U
  let L := U \ H
  let G := H \ C
  have g : gasto D U U = 4 := by have := gastoTotal D ht hn hu; omega
  have h26 : 26 ≤ H.card := by
    have := altosSub D ht hn (Subset.refl U)
    unfold H
    omega
  have ch : C ⊆ H := by
    intro v hv
    obtain ⟨a,b,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,b⟩
  have sub : H ⊆ U := filter_subset _ _
  have su : G ⊆ U := sdiff_subset.trans sub
  have see (v : V) (hv : v ∈ G) : 2 ≤ gasto D U (D.nbIn U v) := by
    obtain ⟨vh,nc⟩ := mem_sdiff.mp hv
    have d : D.degIn U v = 10 := (mem_filter.mp vh).2
    have high : 65 < D.arcsIn (D.nonIn U v) := by
      by_contra! a
      exact nc (mem_filter.mpr ⟨su hv,d,a⟩)
    obtain ⟨_,_,_,_⟩ := gastoAlto D ht hn hu (su hv) d
    have z : falta D U v = 0 := by unfold falta; omega
    have := gastoPartes D (su hv)
    omega
  let w (v : V) := gasto D U (D.nbIn U v)
  have ss : G.card*2 ≤ ∑ v ∈ G, w v := by
    have s := sum_le_sum see
    rw [sum_const,smul_eq_mul] at s
    exact s
  have sum : (∑ v ∈ U, w v) ≤ 36 := by
    have t := gastoVecinos D U
    rw [g] at t
    exact t
  have sp : (∑ v ∈ U \ G, w v) + (∑ v ∈ G, w v) = ∑ v ∈ U, w v := sum_sdiff su
  have eq : G.card + C.card = H.card := card_sdiff_add_card_eq_card ch
  change C.card < 9 at h
  have lc : L.card = 4 := by
    have : L.card + H.card = U.card := card_sdiff_add_card_eq_card sub
    omega
  have free {x y : V} (hx : x ∈ L) (hy : y ∈ U \ G) : ¬ D.Adj x y := by
    intro ad
    obtain ⟨xu,nh⟩ := mem_sdiff.mp hx
    have ne : D.degIn U x ≠ 10 := fun d => nh (mem_filter.mpr ⟨xu,d⟩)
    have pos : 1 ≤ falta D U x := by have := tope10 D ht hn xu; unfold falta; omega
    have m : x ∈ D.nbIn U y := mem_nbIn.mpr ⟨xu,ad⟩
    have t : falta D U x ≤ w y := single_le_sum (fun _ _ => Nat.zero_le _) m
    have b : w y ≤ ∑ v ∈ U \ G, w v := single_le_sum (fun _ _ => Nat.zero_le _) hy
    omega
  obtain ⟨x,hx,p⟩ := Erdos112.Fijos.faltaArista D C ht (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp p
  obtain ⟨yc,yx,na⟩ := mem_nonIn.mp hy
  have cg : C ⊆ U \ G := fun v hv =>
    mem_sdiff.mpr ⟨sub (ch hv),fun q => (mem_sdiff.mp q).2 hv⟩
  have lg : L ⊆ U \ G := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun q => (mem_sdiff.mp hv).2 (mem_sdiff.mp q).1⟩
  have xl : x ∉ L := fun t => (mem_sdiff.mp t).2 (ch hx)
  have yl : y ∉ L := fun t => (mem_sdiff.mp t).2 (ch yc)
  have ir : D.IsIndep L := fun _ a _ b q => free a (lg b) (Or.inl q)
  have ix := isIndep_insert ir (fun _ a => free a (cg hx))
  have iy : D.IsIndep (insert y (insert x L)) := by
    apply isIndep_insert ix
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact fun ad => na ((D.adj_comm _ _).mp ad)
    · exact free a (cg yc)
  have n : y ∉ insert x L := by simp [yx,yl]
  have size := hn.card_lt (insert_subset (sub (ch yc))
    (insert_subset (sub (ch hx)) (show L ⊆ U from sdiff_subset))) iy
  rw [card_insert_of_notMem n,card_insert_of_notMem xl,lc] at size
  omega

theorem perdidasCortos (U : Finset V) :
    (cortos D U 65).card + (cortos D U 64).card ≤ ∑ v ∈ U, perdida D U v := by
  have p (v : V) (_ : v ∈ U) :
      (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 65 then 1 else 0 : ℕ) +
      (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64 then 1 else 0 : ℕ)
      ≤ perdida D U v := by
    unfold perdida
    split_ifs <;> omega
  have k := sum_le_sum p
  rw [sum_add_distrib,← card_filter,← card_filter] at k
  exact k

theorem nueveTotal (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) : 9 ≤ ∑ v ∈ U, perdida D U v := by
  have g := gastoTotal D ht hn hu
  have s := perdidasCortos D U
  by_cases q : D.arcsIn U ≤ 146
  · have := muchos64 D U ht hn hu q
    have := (muchos65 D U ht hn hu (by omega)).1
    omega
  by_cases t : D.arcsIn U = 147
  · have a := altosSub D ht hn (Subset.refl U)
    have m : gasto D U U = 6 := by omega
    by_cases h : (cortos D U 65).card < (altos D U).card
    · have b := (cuentaCortos D U ht hn hu (r:=2) (by decide) h).2
      rw [m] at b
      omega
    omega
  by_cases u : D.arcsIn U = 148
  · have := nueve148 D U ht hn hu u
    omega
  by_cases w : D.arcsIn U = 149
  · exact (pesoAltos D U ht hn hu (by omega)).2 w
  exact nueveRegular D U ht hn hu (by omega)

theorem nueve65 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) :
    (∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64) ∨
    9 ≤ (U.filter fun v => D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65).card := by
  by_cases h : ∃ v ∈ U, D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) ≤ 64
  · exact Or.inl h
  right
  push Not at h
  have p (v : V) (hv : v ∈ U) : perdida D U v =
      (if D.degIn U v = 10 ∧ D.arcsIn (D.nonIn U v) = 65 then 1 else 0) := by
    have := h v hv
    unfold perdida
    split_ifs <;> omega
  have k := nueveTotal D U ht hn hu
  rw [sum_congr rfl p,← card_filter] at k
  exact k

end K63.Puro.Red31
#print axioms K63.Puro.Red31.regular1971
#print axioms K63.Puro.Red31.nueve148
#print axioms K63.Puro.Red31.nueveTotal
#print axioms K63.Puro.Red31.nueve65
