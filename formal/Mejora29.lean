/-
  En orden 29 se pesa cada vértice por su exceso sobre el grado mínimo.
  El corte de un conjunto independiente de vértices de grado mínimo
  controla el peso que puede tener el resto del grafo.
-/
import Quadratic

namespace K63.Puro
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

private theorem weight_cover (w : V → ℕ) (S : Finset V) (N : V → Finset V) :
    ∑ y ∈ S.biUnion N, w y ≤ ∑ v ∈ S, ∑ y ∈ N v, w y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [biUnion_insert, sum_insert hv]
    have : (∑ x ∈ N v ∪ S.biUnion N, w x) + (∑ x ∈ N v ∩ S.biUnion N, w x) =
        (∑ x ∈ N v, w x) + ∑ x ∈ S.biUnion N, w x := sum_union_inter
    omega

/-- El peso de todos los altos se reparte entre los vecinos de S y
un conjunto residual que no puede completar a S hasta seis independientes. -/
theorem weighted_bloc {U S H : Finset V} {b k t : ℕ} (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 6) (su : S ⊆ U) (hu : H ⊆ U) (dis : Disjoint S H)
    (si : D.IsIndep S) (hs : S.card + b = 6) (hb : Forces b k)
    (w : V → ℕ) (pos : ∀ v ∈ H, 1 ≤ w v)
    (cap : ∀ v ∈ S, ∑ y ∈ D.nbIn U v, w y ≤ t) :
    ∃ Y ⊆ H, Y.card < k ∧ H.card ≤ S.card*t + Y.card ∧
      (∑ y ∈ H, w y) ≤ S.card*t + ∑ y ∈ Y, w y := by
  let C := H ∩ S.biUnion (D.nbIn U)
  let Y := H \ C
  have ch : C ⊆ H := inter_subset_left
  have yh : Y ⊆ H := sdiff_subset
  have hc : ∑ y ∈ C, w y ≤ S.card*t := by
    have h := sum_le_card_nsmul S (fun v => ∑ y ∈ D.nbIn U v, w y) t cap
    rw [smul_eq_mul] at h
    exact (sum_le_sum_of_subset (show C ⊆ S.biUnion (D.nbIn U) from inter_subset_right)).trans
      ((weight_cover w S (D.nbIn U)).trans h)
  have size : C.card • 1 ≤ ∑ y ∈ C, w y :=
    card_nsmul_le_sum _ _ _ fun v hv => pos v (ch hv)
  rw [smul_eq_mul,mul_one] at size
  have he : Y.card + C.card = H.card := card_sdiff_add_card_eq_card ch
  have hw : (∑ y ∈ Y, w y) + (∑ y ∈ C, w y) = ∑ y ∈ H, w y := sum_sdiff ch
  refine ⟨Y,yh,?_,by omega,by omega⟩
  apply NoIndepIn.card_lt_of_forces _ ht hb
  intro T ty tb ti
  have th := ty.trans yh
  have dt := disjoint_of_subset_right th dis
  have no (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : ¬ D.Adj y x := by
    intro hyx
    exact (mem_sdiff.mp (ty hy)).2 (mem_inter.mpr
      ⟨th hy,mem_biUnion.mpr ⟨x,hx,mem_nbIn.mpr ⟨hu (th hy),hyx⟩⟩⟩)
  apply hn (S ∪ T) (union_subset su (th.trans hu))
    (by rw [card_union_of_disjoint dt,tb,hs])
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact si x hx y hy hxy
  · exact no x hx y hy (Or.inr hxy)
  · exact no y hy x hx (Or.inl hxy)
  · exact ti x hx y hy hxy

/-- Las dos caras del vecindario se mantienen separadas antes de sumarlas. -/
theorem weight_cost {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    {k : ℕ} (low : ∀ v ∈ U, k ≤ D.degIn U v) {v : V} (hv : v ∈ U) :
    let A := D.outIn U v
    let B := D.inIn U v
    let X := D.nonIn U v
    let w := fun x => D.degIn U x - k
    (D.arcsIn X + 11*A.card + 2*X.card + B.card*k + (∑ x ∈ B, w x) ≤
      D.arcsIn U + 60) ∧
    (D.arcsIn X + 11*B.card + 2*X.card + A.card*k + (∑ x ∈ A, w x) ≤
      D.arcsIn U + 60) ∧
    (∑ x ∈ D.nbIn U v, w x) = (∑ x ∈ A, w x) + (∑ x ∈ B, w x) := by
  let X := D.nonIn U v
  let w := fun x => D.degIn U x - k
  have aux (S T : Finset V) (su : S ⊆ U) (tu : T ⊆ U) (si : D.IsIndep S)
      (dis : Disjoint S X)
      (eq : D.arcsIn U = D.arcsIn X + S.card + D.between S X + (∑ x ∈ T, D.degIn U x)) :
      D.arcsIn X + 11*S.card + 2*X.card + T.card*k + (∑ x ∈ T, w x) ≤
        D.arcsIn U + 60 := by
    have hs := hn.card_lt su si
    have cut := Direct.wide_cut D (r:=5-S.card) ht si dis
      (hn.mono (union_subset su (D.nonIn_subset U v))) (hn.nonIn hv) (by omega)
    have hsum : (∑ x ∈ T, D.degIn U x) = ∑ x ∈ T, (w x + k) :=
      sum_congr rfl fun x hx => (Nat.sub_add_cancel (low x (tu hx))).symm
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hsum
    omega
  obtain ⟨ea,eb⟩ := cost D hv ht
  refine ⟨aux _ _ (D.outIn_subset U v) (D.inIn_subset U v) (isIndep_outIn ht U v)
    (D.disjoint_outIn_nonIn U v) ea,
    aux _ _ (D.inIn_subset U v) (D.outIn_subset U v) (isIndep_inIn ht U v)
    (D.disjoint_inIn_nonIn U v) eb,?_⟩
  have eq : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_nbIn, mem_union, mem_outIn, mem_inIn, Adj]
    tauto
  have dis : Disjoint (D.outIn U v) (D.inIn U v) :=
    disjoint_left.mpr fun x hx hy => D.asymm v x (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  rw [eq, sum_union dis]

theorem weight_total {U : Finset V} {k : ℕ} (low : ∀ v ∈ U, k ≤ D.degIn U v) :
    let L := U.filter fun x => D.degIn U x = k
    let H := U \ L
    let w := fun x => D.degIn U x - k
    (∑ x ∈ H, w x) + U.card*k = 2*D.arcsIn U ∧ ∀ x ∈ H, 1 ≤ w x := by
  let L := U.filter fun x => D.degIn U x = k
  let w := fun x => D.degIn U x - k
  have lu : L ⊆ U := filter_subset _ _
  have z : ∑ x ∈ L, w x = 0 := sum_eq_zero fun x hx => by
    unfold w
    rw [(mem_filter.mp hx).2, Nat.sub_self]
  have hw : (∑ x ∈ U, D.degIn U x) = ∑ x ∈ U, (w x + k) :=
    sum_congr rfl fun x hx => (Nat.sub_add_cancel (low x hx)).symm
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_sdiff (f:=w) lu,z,add_zero] at hw
  refine ⟨hw.symm.trans (D.between_self U),?_⟩
  intro x hx
  obtain ⟨xu,xl⟩ := mem_sdiff.mp hx
  have ne : D.degIn U x ≠ k := fun he => xl (mem_filter.mpr ⟨xu,he⟩)
  have := low x xu
  change 1 ≤ D.degIn U x - k
  omega

private theorem low29 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 29) (he : D.arcsIn U ≤ 123)
    (hf : ∀ X : Finset V, D.NoIndepIn X 5 →
      ((X.card = 20 → 66 ≤ D.arcsIn X) ∧ (X.card = 21 → 76 ≤ D.arcsIn X) ∧
        (X.card = 22 → 88 ≤ D.arcsIn X)))
    {k : ℕ} (low : ∀ v ∈ U, k ≤ D.degIn U v) (hk : k ≤ 8)
    {v : V} (hv : v ∈ U) (hd : D.degIn U v = k) :
    let L := U.filter fun x => D.degIn U x = k
    let w := fun x => D.degIn U x - k
    122 ≤ D.arcsIn U ∧
      (∑ x ∈ D.nbIn U v, w x) ≤ 4 ∧
      (k ≤ 7 → ¬ D.NoIndepIn L 3) ∧
      (k = 8 → (∑ x ∈ D.nbIn U v, w x) ≤ 2*D.arcsIn U - 244 ∧
        ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 9) := by
  let L := U.filter fun x => D.degIn U x = k
  let w := fun x => D.degIn U x - k
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨ha,hb,hx,hs⟩ := local_bounds ht hn forces_5_23 hv
  change A.card ≤ 5 at ha
  change B.card ≤ 5 at hb
  change X.card < 23 at hx
  change U.card = 1 + A.card + B.card + X.card at hs
  have dv : A.card + B.card = k := (D.degIn_eq U v).symm.trans hd
  obtain ⟨h20,h21,h22⟩ := hf X (hn.nonIn hv)
  obtain ⟨ca,cb,eq⟩ := weight_cost D ht hn low hv
  change D.arcsIn X + 11*A.card + 2*X.card + B.card*k + (∑ x ∈ B, w x) ≤
    D.arcsIn U + 60 at ca
  change D.arcsIn X + 11*B.card + 2*X.card + A.card*k + (∑ x ∈ A, w x) ≤
    D.arcsIn U + 60 at cb
  change (∑ x ∈ D.nbIn U v, w x) = (∑ x ∈ A, w x) + (∑ x ∈ B, w x) at eq
  have large (S : Finset V) (su : S ⊆ U) (si : D.IsIndep S)
      (no : D.NoIndepIn L 3) (z : ∑ x ∈ S, w x = 0) : S.card < 3 := by
    refine no.card_lt ?_ si
    intro x hx
    have e : w x ≤ ∑ y ∈ S, w y := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hx
    have := low x (su hx)
    unfold w at e z
    exact mem_filter.mpr ⟨su hx,by omega⟩
  have inn := large B (D.inIn_subset U v) (isIndep_inIn ht _ _)
  have out := large A (D.outIn_subset U v) (isIndep_outIn ht _ _)
  change 122 ≤ D.arcsIn U ∧ (∑ x ∈ D.nbIn U v, w x) ≤ 4 ∧
    (k ≤ 7 → ¬ D.NoIndepIn L 3) ∧
    (k = 8 → (∑ x ∈ D.nbIn U v, w x) ≤ 2*D.arcsIn U - 244 ∧
      ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 9)
  rcases (show k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl|rfl|rfl
  · refine ⟨by omega,by omega,?_,by omega⟩
    intro _ ni
    have := inn ni
    have := out ni
    omega
  · refine ⟨by omega,by omega,?_,by omega⟩
    intro _ ni
    have := inn ni
    have := out ni
    omega
  refine ⟨by omega,by omega,by omega,fun _ => ⟨by omega,?_⟩⟩
  intro x xu hxv
  have one : w x ≤ 1 := by
    rcases hxv with h|h
    · have hB : x ∈ B := mem_inIn.mpr ⟨xu,h⟩
      have e : w x ≤ ∑ y ∈ B, w y := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hB
      omega
    · have hA : x ∈ A := mem_outIn.mpr ⟨xu,h⟩
      have e : w x ≤ ∑ y ∈ A, w y := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hA
      omega
  unfold w at one
  omega

/-- Tres vértices de grado diez aislados del bloque de mínimos
serían universales en un conjunto de a lo sumo once vértices. -/
private theorem impossible_three {U L H Y : Finset V} (ht : ¬ D.HasTT)
    (hh : H = U \ L) (hy : Y ⊆ H) (size : H.card ≤ 11)
    (three : Y.card = 3) (ten : ∀ v ∈ Y, D.degIn U v = 10)
    (bound : ∀ v ∈ L, ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 9) : False := by
  have full (v : V) (hv : v ∈ Y) : insert v (D.nbIn U v) = H := by
    have sub : insert v (D.nbIn U v) ⊆ H := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hy hv
      obtain ⟨xu,hxv⟩ := mem_nbIn.mp hx
      rw [hh]
      refine mem_sdiff.mpr ⟨xu,fun xl => ?_⟩
      have vu : v ∈ U := (mem_sdiff.mp (show v ∈ U \ L from hh ▸ hy hv)).1
      have := bound x xl v vu ((D.adj_comm x v).mp hxv)
      have := ten v hv
      omega
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem (show v ∉ D.nbIn U v from fun h =>
      D.not_adj_self v (mem_nbIn.mp h).2)]
    change H.card ≤ D.degIn U v + 1
    rw [ten v hv]
    exact size
  have adj (x : V) (hx : x ∈ H) (v : V) (hv : v ∈ Y) (ne : x ≠ v) : D.Adj x v := by
    rw [← full v hv] at hx
    exact (mem_nbIn.mp ((mem_insert.mp hx).resolve_left ne)).2
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp (show 2 < Y.card by omega)
  have hcH : H.card = 11 := by
    rw [← full a ha,card_insert_of_notMem (show a ∉ D.nbIn U a from fun h =>
      D.not_adj_self a (mem_nbIn.mp h).2)]
    change D.degIn U a + 1 = 11
    rw [ten a ha]
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (H \ Y).card by rw [card_sdiff_of_subset hy]; omega)
  obtain ⟨dh,dny⟩ := mem_sdiff.mp hd
  exact ht (D.hasTT_of_four (adj d dh a ha (fun h => dny (h.symm ▸ ha)))
    (adj d dh b hb (fun h => dny (h.symm ▸ hb))) (adj d dh c hc (fun h => dny (h.symm ▸ hc)))
    (adj a (hy ha) b hb hab) (adj a (hy ha) c hc hac) (adj b (hy hb) c hc hbc))

/-- La combinación de los tres núcleos de órdenes 20 a 22 y del peso
de los vértices de grado alto impone al menos 124 arcos. -/
theorem mejor29 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 29)
    (hf : ∀ X : Finset V, D.NoIndepIn X 5 →
      ((X.card = 20 → 66 ≤ D.arcsIn X) ∧ (X.card = 21 → 76 ≤ D.arcsIn X) ∧
        (X.card = 22 → 88 ≤ D.arcsIn X))) : 124 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U ≤ 123 := by omega
  have hun : U.Nonempty := card_pos.mp (by omega)
  have hex : ∃ t, ∃ v ∈ U, D.degIn U v = t := by
    obtain ⟨x,hx⟩ := hun
    exact ⟨_,x,hx,rfl⟩
  let k := Nat.find hex
  obtain ⟨v,hv,hd⟩ := Nat.find_spec hex
  have hmin (x : V) (hx : x ∈ U) : k ≤ D.degIn U x := Nat.find_min' hex ⟨x,hx,rfl⟩
  have hk : k ≤ 8 := by
    have hsum := card_nsmul_le_sum U (fun x => D.degIn U x) k hmin
    rw [smul_eq_mul,hu] at hsum
    have tot : (∑ x ∈ U, D.degIn U x) = 2*D.arcsIn U := D.between_self U
    omega
  let L := U.filter fun x => D.degIn U x = k
  let H := U \ L
  let w := fun x => D.degIn U x - k
  have lu : L ⊆ U := filter_subset _ _
  have sub : H ⊆ U := sdiff_subset
  have dis : Disjoint L H := disjoint_left.mpr fun _ hl hh => (mem_sdiff.mp hh).2 hl
  have size : H.card + L.card = 29 := (card_sdiff_add_card_eq_card lu).trans hu
  obtain ⟨sum,pos⟩ := weight_total D hmin
  change (∑ x ∈ H, w x) + U.card*k = 2*D.arcsIn U at sum
  change ∀ x ∈ H, 1 ≤ w x at pos
  rw [hu] at sum
  have upper (x : V) (hx : x ∈ H) : w x ≤ 10-k := by
    obtain ⟨a,b,_⟩ := local_bounds ht hn forces_5_23 (sub hx)
    unfold w
    rw [D.degIn_eq]
    omega
  have small := low29 D ht hn hu he hf hmin hk hv hd
  have near (x : V) (hx : x ∈ L) :=
    low29 D ht hn hu he hf hmin hk (lu hx) (mem_filter.mp hx).2
  have eq8 : k = 8 := by
    by_contra ne
    have tri : ¬ D.NoIndepIn L 3 := small.2.2.1 (by omega)
    unfold NoIndepIn at tri
    push Not at tri
    obtain ⟨S,sl,s3,si⟩ := tri
    obtain ⟨Y,yh,y9,_,cost⟩ := weighted_bloc D (t:=4) ht hn (sl.trans lu) sub
      (disjoint_of_subset_left sl dis) si (by rw [s3]) forces_3_9 w pos
      (fun x hx => (near x (sl hx)).2.1)
    have hcap := sum_le_card_nsmul Y (fun x => w x) (10-k) (fun x hx => upper x (yh hx))
    rw [smul_eq_mul] at hcap
    have cap := Nat.mul_le_mul_right (10-k) (show Y.card ≤ 8 by omega)
    have emin := small.1
    omega
  have hcard := card_nsmul_le_sum H (fun x => w x) 1 pos
  rw [smul_eq_mul,mul_one] at hcard
  obtain ⟨S,sl,s4,si⟩ := (forces_4_15.exists_of_card_le D
    (show 15 ≤ L.card by omega)).resolve_left ht
  obtain ⟨Y,yh,y4,hsize,cost⟩ := weighted_bloc D (t:=2*D.arcsIn U - 244) ht hn
    (sl.trans lu) sub (disjoint_of_subset_left sl dis) si (by rw [s4]) forces_2_4 w pos
    (fun x hx => ((near x (sl hx)).2.2.2 eq8).1)
  have cap (x : V) (hx : x ∈ Y) : w x ≤ 2 := by have := upper x (yh hx); omega
  have hcap := sum_le_card_nsmul Y (fun x => w x) 2 cap
  rw [smul_eq_mul] at hcap
  rw [s4] at hsize cost
  have emin := small.1
  refine impossible_three D ht (show H = U \ L from rfl) yh (by omega) (by omega)
    ?_ (fun x hx => ((near x hx).2.2.2 eq8).2)
  intro x hx
  have hrest := sum_le_card_nsmul (Y.erase x) (fun y => w y) 2 fun z hz => cap z (mem_of_mem_erase hz)
  rw [card_erase_of_mem hx,smul_eq_mul] at hrest
  have split := sum_erase_add _ w hx
  have exact2 : w x = 2 := by have := cap x hx; omega
  unfold w at exact2
  omega

end K63.Puro

#print axioms K63.Puro.mejor29
