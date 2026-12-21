import Nucleo71

/-!
En un grafo orientado sin TT ni cinco independientes de orden 19,
la hipótesis de a lo sumo 56 arcos obliga a que los vértices de grado
cinco tengan entre sí grado mínimo cuatro. El recuento de caminos de
dos pasos entre ellos da una contradicción. La prueba no usa censos.
-/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000
variable {V : Type} (D : OGraph V)

namespace Diecinueve

/-- Al quitar el soporte de una pareja independiente en X quedan a lo sumo ocho puntos. -/
theorem par {U X S : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (su : S ⊆ U) (xu : X ⊆ U) (hd : Disjoint S X) (hi : D.IsIndep S)
    (cs : S.card = 2) : X.card ≤ D.between S X + 8 := by
  let M := X.filter fun x => D.degIn S x = 0
  have mx : M ⊆ X := filter_subset _ _
  have no : D.NoIndepIn M 3 := by
    intro W sub h3 ind
    have dis := hd.mono_right (sub.trans mx)
    have miss (s : V) (hs : s ∈ S) (x : V) (hx : x ∈ W) (h : D.Adj s x) : False := by
      have pos : 0 < D.degIn S x := card_pos.mpr ⟨s,mem_nbIn.mpr ⟨hs,h⟩⟩
      exact (Nat.ne_of_gt pos) (mem_filter.mp (sub hx)).2
    apply hn (S ∪ W) (union_subset su (sub.trans (mx.trans xu)))
      (by rw [card_union_of_disjoint dis,cs,h3])
    intro x hx y hy a
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hi _ hx _ hy a
    · exact miss _ hx _ hy (Or.inl a)
    · exact miss _ hy _ hx (Or.inr a)
    · exact ind _ hx _ hy a
  have small := no.card_lt_of_forces ht forces_3_9
  have h (x : V) (_ : x ∈ X) :
      1 ≤ D.degIn S x + if D.degIn S x = 0 then 1 else 0 := by split_ifs <;> omega
  have k := sum_le_sum h
  rw [sum_add_distrib,←card_filter,sum_const,smul_eq_mul,mul_one] at k
  change X.card ≤ D.between S X + M.card at k
  omega

/-- Servicio de las tres cotas en los tamaños 2, 3 y 4. -/
theorem lado {U S X : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (su : S ⊆ U) (xu : X ⊆ U) (hd : Disjoint S X) (hi : D.IsIndep S)
    (nx : D.NoIndepIn X 4) :
    (S.card = 2 → X.card ≤ D.between S X + 8) ∧
    (S.card = 3 → 2*X.card ≤ D.between S X + 16) ∧
    (S.card = 4 → 2*X.card ≤ D.between S X + 8) := by
  have no := hn.mono (union_subset su xu)
  refine ⟨par D ht hn su xu hd hi,?_,?_⟩
  · intro s
    have := cut_near D ht hi hd (by rw [s]; exact no) (by rw [s]; exact nx)
    omega
  · intro s
    have := lemma2 ht hi hd (by rw [s]; exact no)
    omega

theorem cotas {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U ≤ 57) {v : V} (hv : v ∈ U) :
    5 ≤ D.degIn U v ∧ D.degIn U v ≤ 8 := by
  have lo (x : V) (hx : x ∈ U) : 4 ≤ D.degIn U x := by
    have := unionDegree D U hx
    have := (hn.nonIn hx).card_lt_of_forces ht forces_4_15
    omega
  have dv := D.degIn_eq U v
  obtain ⟨a,b,_,_⟩ := local_bounds ht hn forces_4_15 hv
  refine ⟨?_,by omega⟩
  by_contra! h
  have cx : (D.nonIn U v).card = 14 := by
    have := lo v hv
    have := unionDegree D U hv
    omega
  have dx := mejora14 D _ ht (hn.nonIn hv) cx
  have xa := D.outIn_subset U v
  have xb := D.inIn_subset U v
  have xx := D.nonIn_subset U v
  obtain ⟨a2,a3,a4⟩ := lado D ht hn xa xx (D.disjoint_outIn_nonIn U v)
    (isIndep_outIn ht U v) (hn.nonIn hv)
  obtain ⟨b2,b3,b4⟩ := lado D ht hn xb xx (D.disjoint_inIn_nonIn U v)
    (isIndep_inIn ht U v) (hn.nonIn hv)
  have la := card_nsmul_le_sum (D.outIn U v) (fun x => D.degIn U x) 4 (fun x hx => lo x (xa hx))
  have lb := card_nsmul_le_sum (D.inIn U v) (fun x => D.degIn U x) 4 (fun x hx => lo x (xb hx))
  rw [smul_eq_mul] at la lb
  obtain ⟨ca,cb⟩ := cost D hv ht
  omega

/-- En orden 19 dos vértices no adyacentes de grado cinco tienen a lo
sumo un vecino común. No se restringe el total de arcos. -/
theorem comun {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) {v w : V} (hv : v ∈ U) (dv : D.degIn U v = 5)
    (hw : w ∈ D.nonIn U v) (dw : D.degIn U w = 5) :
    D.degIn (D.nbIn U v) w ≤ 1 := by
  have a := unionDegree D U hv
  have b := unionDegree D _ hw
  have c := ((hn.nonIn hv).nonIn hw).card_lt_of_forces ht forces_3_9
  have sub : D.nbIn (D.nbIn U v) w ∪ D.nbIn (D.nonIn U v) w ⊆ D.nbIn U w := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨m,e⟩ := mem_nbIn.mp h
      exact mem_nbIn.mpr ⟨(mem_nbIn.mp m).1,e⟩
    · obtain ⟨m,e⟩ := mem_nbIn.mp h
      exact mem_nbIn.mpr ⟨(mem_nonIn.mp m).1,e⟩
  have dis : Disjoint (D.nbIn (D.nbIn U v) w) (D.nbIn (D.nonIn U v) w) := by
    apply disjoint_left.mpr
    intro x h k
    exact (mem_nonIn.mp (mem_nbIn.mp k).1).2.2 (mem_nbIn.mp (mem_nbIn.mp h).1).2
  have n := card_le_card sub
  rw [card_union_of_disjoint dis] at n
  unfold degIn at dw b ⊢
  omega

/-- Dos puntos independientes de grado cinco que comparten v ya no
pueden compartir otro punto de U. -/
theorem unContacto {U T : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) {v : V} (hv : v ∈ U) (ti : D.IsIndep T)
    (tn : T ⊆ D.nbIn U v) (td : ∀ t ∈ T, D.degIn U t = 5)
    {s : V} (hs : s ∈ U) (ne : s ≠ v) : D.degIn T s ≤ 1 := by
  apply card_le_one.mpr
  intro t ht' r hr'
  obtain ⟨tm,ts⟩ := mem_nbIn.mp ht'
  obtain ⟨rm,rs⟩ := mem_nbIn.mp hr'
  obtain ⟨tu,tv⟩ := mem_nbIn.mp (tn tm)
  obtain ⟨ru,rv⟩ := mem_nbIn.mp (tn rm)
  by_contra h
  have rx : r ∈ D.nonIn U t := mem_nonIn.mpr
    ⟨ru,Ne.symm h,fun a => a.elim (ti r rm t tm) (ti t tm r rm)⟩
  have eq := card_le_one.mp (comun D ht hn hu tu (td _ tm) rx (td _ rm))
  apply ne
  exact eq s (mem_nbIn.mpr ⟨mem_nbIn.mpr ⟨hs,(D.adj_comm _ _).mp ts⟩,
    (D.adj_comm _ _).mp rs⟩) v (mem_nbIn.mpr ⟨mem_nbIn.mpr ⟨hv,(D.adj_comm _ _).mp tv⟩,
    (D.adj_comm _ _).mp rv⟩)

/-- Presupuesto de los vecinos de un vértice de grado cinco. Se nombra
S el lado largo y T el corto, sin cambiar la orientación de D. -/
private theorem presupuesto {U S T : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U ≤ 56)
    (lo : ∀ x ∈ U, 5 ≤ D.degIn U x)
    {v : V} (hv : v ∈ U) (dv : D.degIn U v = 5)
    (si : D.IsIndep S) (ti : D.IsIndep T) (sh : 3 ≤ S.card)
    (part : D.nbIn U v = S ∪ T)
    (eq : D.arcsIn U = D.arcsIn (D.nonIn U v) + S.card +
      D.between S (D.nonIn U v) + ∑ x ∈ T, D.degIn U x)
    (ds : Disjoint S (D.nonIn U v)) (st : Disjoint S T) :
    (∑ x ∈ D.nbIn U v, D.degIn U x) ≤ 26 := by
  let X := D.nonIn U v
  have cx : X.card = 13 := by have := unionDegree D U hv; unfold X; omega
  have dx : 33 ≤ D.arcsIn X := density13 D _ ht (hn.nonIn hv) cx
  have sn : S ⊆ D.nbIn U v := part ▸ subset_union_left
  have tn : T ⊆ D.nbIn U v := part ▸ subset_union_right
  have su (s : V) (hs : s ∈ S) := (mem_nbIn.mp (sn hs)).1
  have tu (t : V) (ht : t ∈ T) := (mem_nbIn.mp (tn ht)).1
  obtain ⟨_,s3,s4⟩ := lado D ht hn (show S ⊆ U from fun {x} hx => su x hx)
    (D.nonIn_subset U v) ds si (hn.nonIn hv)
  have size : S.card + T.card = 5 := by
    unfold degIn at dv
    rw [part,card_union_of_disjoint st] at dv
    exact dv
  have lt := card_nsmul_le_sum T (fun x => D.degIn U x) 5 (fun x hx => lo x (tu x hx))
  rw [smul_eq_mul] at lt
  have cap := hn.card_lt (show S ⊆ U from fun {x} hx => su x hx) si
  change D.arcsIn U = D.arcsIn X + S.card + D.between S X + ∑ x ∈ T, D.degIn U x at eq
  change S.card = 3 → 2*X.card ≤ D.between S X + 16 at s3
  change S.card = 4 → 2*X.card ≤ D.between S X + 8 at s4
  have long : S.card = 3 := by omega
  have td (t : V) (h : t ∈ T) : D.degIn U t = 5 := by
    apply (sum_eq_sum_iff_of_le (fun x hx => lo x (tu x hx))).mp _ t h |>.symm
    rw [sum_const, smul_eq_mul]
    omega
  have cut (s : V) (hs : s ∈ S) : D.degIn U s ≤ 2 + D.degIn X s := by
    have ne : s ≠ v := by
      intro h
      have := (mem_nbIn.mp (sn hs)).2
      exact D.not_adj_self v (h ▸ this)
    have sm := unContacto D ht hn hu hv ti tn td (su _ hs) ne
    have sub : D.nbIn U s ⊆ insert v (D.nbIn T s ∪ D.nbIn X s) := by
      intro x hx
      obtain ⟨xu,xs⟩ := mem_nbIn.mp hx
      by_cases h : x = v
      · exact mem_insert.mpr (Or.inl h)
      apply mem_insert_of_mem
      by_cases a : D.Adj x v
      · have m : x ∈ S ∪ T := part ▸ mem_nbIn.mpr ⟨xu,a⟩
        rcases mem_union.mp m with hx|hx
        · exact False.elim (xs.elim (si x hx s hs) (si s hs x hx))
        exact mem_union_left _ (mem_nbIn.mpr ⟨hx,xs⟩)
      exact mem_union_right _ (mem_nbIn.mpr ⟨mem_nonIn.mpr ⟨xu,h,a⟩,xs⟩)
    have k := (card_le_card sub).trans (card_insert_le _ _)
    have l := card_union_le (D.nbIn T s) (D.nbIn X s)
    unfold degIn at sm ⊢
    omega
  have k := sum_le_sum cut
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  change (∑ x ∈ S, D.degIn U x) ≤ S.card * 2 + D.between X S at k
  rw [K63.Puro.symm D X S] at k
  rw [part,sum_union st]
  omega

theorem local56 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (he : D.arcsIn U ≤ 56)
    {v : V} (hv : v ∈ U) (dv : D.degIn U v = 5) :
    (∑ x ∈ D.nbIn U v, D.degIn U x) ≤ 26 := by
  have lo (x : V) (hx : x ∈ U) := (cotas D ht hn hu (by omega) hx).1
  have part : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_union,mem_outIn,mem_inIn,mem_nbIn,Adj]
    tauto
  have dis : Disjoint (D.outIn U v) (D.inIn U v) := by
    exact disjoint_left.mpr fun x hx hy => D.asymm _ _ (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  obtain ⟨ca,cb⟩ := cost D hv ht
  have := D.degIn_eq U v
  by_cases a : 3 ≤ (D.outIn U v).card
  · exact presupuesto D ht hn hu he lo hv dv (isIndep_outIn ht _ _) (isIndep_inIn ht _ _)
      a part ca (D.disjoint_outIn_nonIn _ _) dis
  · rw [union_comm] at part
    exact presupuesto D ht hn hu he lo hv dv (isIndep_inIn ht _ _) (isIndep_outIn ht _ _)
      (by omega) part cb (D.disjoint_inIn_nonIn _ _) dis.symm

/-- En el subgrafo de grado cinco tampoco admiten dos vecinos comunes
los pares adyacentes. De existir ese par, los dos comunes serían
independientes y compartirían los extremos. -/
theorem unoEnL {U L : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (lu : L ⊆ U) (dl : ∀ t ∈ L, D.degIn U t = 5)
    {v x : V} (hv : v ∈ L) (hx : x ∈ L) (ne : x ≠ v) :
    D.degIn (D.nbIn L v) x ≤ 1 := by
  let T := D.nbIn (D.nbIn L v) x
  have lm (t : V) (h : t ∈ T) := (mem_nbIn.mp (mem_nbIn.mp h).1).1
  have tn : T ⊆ D.nbIn U v := by
    intro t h
    exact mem_nbIn.mpr ⟨lu (lm _ h),(mem_nbIn.mp (mem_nbIn.mp h).1).2⟩
  by_cases a : D.Adj x v
  · have ti : D.IsIndep T := by
      rcases a with xv|vx
      · have sub (t : V) (h : t ∈ T) : t ∈ D.outIn U v := by
          refine mem_outIn.mpr ⟨lu (lm _ h),?_⟩
          rcases (mem_nbIn.mp (tn h)).2 with tv|vt
          · rcases (mem_nbIn.mp h).2 with tx|xt
            · exact False.elim (ht ⟨t,x,v,tx,xv,tv⟩)
            exact False.elim (ht ⟨x,t,v,xt,tv,xv⟩)
          exact vt
        exact fun t h r k => isIndep_outIn ht U v t (sub _ h) r (sub _ k)
      · have sub (t : V) (h : t ∈ T) : t ∈ D.inIn U v := by
          refine mem_inIn.mpr ⟨lu (lm _ h),?_⟩
          rcases (mem_nbIn.mp (tn h)).2 with tv|vt
          · exact tv
          rcases (mem_nbIn.mp h).2 with tx|xt
          · exact False.elim (ht ⟨v,t,x,vt,tx,vx⟩)
          exact False.elim (ht ⟨v,x,t,vx,xt,vt⟩)
        exact fun t h r k => isIndep_inIn ht U v t (sub _ h) r (sub _ k)
    have h := unContacto D ht hn hu (lu hv) ti tn (fun t m => dl t (lm t m)) (lu hx) ne
    have tw : T ⊆ D.nbIn T x := fun {t} m => mem_nbIn.mpr ⟨m,(mem_nbIn.mp m).2⟩
    exact (card_le_card tw).trans h
  · have u := comun D ht hn hu (lu hv) (dl _ hv)
      (mem_nonIn.mpr ⟨lu hx,ne,a⟩) (dl _ hx)
    exact (card_le_card (show T ⊆ D.nbIn (D.nbIn U v) x from
      fun {t} h => mem_nbIn.mpr ⟨tn h,(mem_nbIn.mp h).2⟩)).trans u

/-- Conteo de caminos de longitud dos. -/
theorem trece {U L : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) (lu : L ⊆ U) (dl : ∀ x ∈ L, D.degIn U x = 5)
    (minL : ∀ x ∈ L, 4 ≤ D.degIn L x) {v : V} (hv : v ∈ L) : 13 ≤ L.card := by
  let B := D.nbIn L v
  have k := card_nsmul_le_sum B (fun x => D.degIn L x) 4
    (fun x hx => minL x (mem_nbIn.mp hx).1)
  change B.card • (4:ℕ) ≤ D.between L B at k
  rw [smul_eq_mul,K63.Puro.symm D L B] at k
  have up := sum_le_card_nsmul (L.erase v) (fun x => D.degIn B x) 1
    (fun x h => unoEnL D ht hn hu lu dl hv (mem_erase.mp h).2 (mem_erase.mp h).1)
  rw [card_erase_of_mem hv,smul_eq_mul,mul_one] at up
  have s := sum_erase_add L (fun x => D.degIn B x) hv
  have f : D.degIn B v ≤ B.card := card_filter_le _ _
  have g : 4 ≤ B.card := minL _ hv
  unfold between at k
  omega

end Diecinueve

/-- Cota sin hipótesis externas para F₅ de orden diecinueve. -/
theorem densidad19 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 19) : 57 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U ≤ 56 := by omega
  have b (x : V) (m : x ∈ U) := Diecinueve.cotas D ht hn hu (by omega) m
  let L := U.filter fun x => D.degIn U x = 5
  have lu : L ⊆ U := filter_subset _ _
  have dl (x : V) (m : x ∈ L) := (mem_filter.mp m).2
  have loc (v : V) (hv : v ∈ L) := Diecinueve.local56 D ht hn hu he (lu hv) (dl v hv)
  have minL (v : V) (hv : v ∈ L) : 4 ≤ D.degIn L v := by
    have p (x : V) (m : x ∈ D.nbIn U v) :
        6 ≤ D.degIn U x + if D.degIn U x = 5 then 1 else 0 := by
      have := b x (mem_nbIn.mp m).1
      split_ifs <;> omega
    have eq : ((D.nbIn U v).filter fun x => D.degIn U x = 5) = D.nbIn L v := by
      ext x
      simp only [L,mem_filter,mem_nbIn]
      tauto
    have s := sum_le_sum p
    have c : (D.nbIn U v).card = 5 := dl v hv
    rw [sum_add_distrib,←card_filter,eq,sum_const,c,smul_eq_mul] at s
    have := loc v hv
    unfold degIn at s this ⊢
    omega
  have cap (v : V) (hv : v ∈ L) (x : V) (hx : x ∈ D.nbIn U v) : D.degIn U x ≤ 6 := by
    have low := card_nsmul_le_sum ((D.nbIn U v).erase x) (fun y => D.degIn U y) 5
      (fun y hy => (b y (mem_nbIn.mp (mem_erase.mp hy).2).1).1)
    have c : (D.nbIn U v).card = 5 := dl v hv
    rw [card_erase_of_mem hx,c,smul_eq_mul] at low
    have := loc v hv
    have := sum_erase_add (D.nbIn U v) (fun y => D.degIn U y) hx
    omega
  have hand : ∑ x ∈ U, D.degIn U x = 2*D.arcsIn U := D.between_self _
  obtain ⟨v,hv⟩ : L.Nonempty := by
    by_contra hh
    have lo (x : V) (m : x ∈ U) : 6 ≤ D.degIn U x := by
      have := b x m
      have ne : D.degIn U x ≠ 5 := fun k => hh ⟨x,mem_filter.mpr ⟨m,k⟩⟩
      omega
    have s := card_nsmul_le_sum U (fun x => D.degIn U x) 6 lo
    rw [hu,smul_eq_mul] at s
    omega
  have c := Diecinueve.trece D ht hn hu lu dl minL hv
  have sz := card_sdiff_add_card_eq_card lu
  have six (x : V) (hx : x ∈ U) : D.degIn U x ≤ 6 := by
    by_contra! p
    have sub : D.nbIn U x ⊆ U \ L := by
      intro y hy
      obtain ⟨yu,yx⟩ := mem_nbIn.mp hy
      refine mem_sdiff.mpr ⟨yu,fun yl => ?_⟩
      exact (not_le.mpr p) (cap y yl x (mem_nbIn.mpr ⟨hx,(D.adj_comm _ _).mp yx⟩))
    have z : D.degIn U x ≤ (U \ L).card := card_le_card sub
    omega
  have eq := sum_sdiff (f:=fun x => D.degIn U x) lu
  rw [sum_congr rfl dl,sum_const,smul_eq_mul,hand] at eq
  have s := sum_le_card_nsmul (U \ L) (fun x => D.degIn U x) 6
    (fun x hx => six x (mem_sdiff.mp hx).1)
  rw [smul_eq_mul] at s
  have n := unionDegree D U (lu hv)
  have dx := density13 D _ ht (hn.nonIn (lu hv)) (by have := dl v hv; omega)
  obtain ⟨a,b⟩ := cost D (lu hv) ht
  have dv := D.degIn_eq U v
  have lo (Y : Finset V) (sub : Y ⊆ U) : Y.card * 5 ≤ ∑ y ∈ Y, D.degIn U y := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun y hy => (Diecinueve.cotas D ht hn hu
      (by omega) (sub hy)).1)
  have ia := D.outIn_subset U v
  have ib := D.inIn_subset U v
  have la := lo _ ia
  have lb := lo _ ib
  obtain ⟨_,a3,a4⟩ := Diecinueve.lado D ht hn ia (D.nonIn_subset U v)
    (D.disjoint_outIn_nonIn U v) (isIndep_outIn ht U v) (hn.nonIn (lu hv))
  obtain ⟨_,b3,b4⟩ := Diecinueve.lado D ht hn ib (D.nonIn_subset U v)
    (D.disjoint_inIn_nonIn U v) (isIndep_inIn ht U v) (hn.nonIn (lu hv))
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_4_15 (lu hv)
  have := dl v hv
  omega

theorem alto57 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (h : D.degIn U v = 10) :
    57 ≤ D.arcsIn (D.nonIn U v) :=
  densidad19 D _ ht (hn.nonIn hv) (by have := unionDegree D U hv; omega)

end K63.Puro.Red31
#print axioms K63.Puro.Red31.densidad19
#print axioms K63.Puro.Red31.alto57
