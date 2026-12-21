import Mejora21
import Media

/-!
En orden 21, un contraejemplo con 76 arcos tendría 16 vértices de grado
siete y cinco de grado ocho. Los contactos de un vértice de grado siete
con los de grado ocho están todos en un mismo semivecindario, por lo que
no puede haber un triángulo con exactamente dos vértices de grado ocho.

Al contar los triángulos por un vértice de grado ocho se demuestra que
tiene a lo sumo dos vecinos de ese grado. Tres vértices de grado ocho que
formasen un triángulo tendrían entonces 18 vecinos distintos de grado siete.
Descartado ese triángulo se repite la cuenta, usando además que dos vértices
no adyacentes de grado siete tienen a lo sumo tres vecinos comunes.
-/

namespace K63.Puro

open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

namespace SeventySeven

private theorem min21 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 21) (he : D.arcsIn U = 76)
    (h14 : ∀ X : Finset V, D.NoIndepIn X 4 → X.card = 14 → 42 ≤ D.arcsIn X) :
    ∀ x ∈ U, 7 ≤ D.degIn U x := by
  let L := U.filter fun x => D.degIn U x = 6
  let H := U \ L
  have lu : L ⊆ U := filter_subset _ _
  have sub : H ⊆ U := sdiff_subset
  have low (x : V) (hx : x ∈ U) : 6 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨a,b,c,d⟩ := local_bounds ht hn forces_4_15 hx
    rw [D.degIn_eq]
    omega
  have six (x : V) (hx : x ∈ L) : D.degIn U x = 6 := (mem_filter.mp hx).2
  have seven (x : V) (hx : x ∈ H) : 7 ≤ D.degIn U x := by
    obtain ⟨xu,xl⟩ := mem_sdiff.mp hx
    have ne : D.degIn U x ≠ 6 := fun h => xl (mem_filter.mpr ⟨xu,h⟩)
    have := low x xu
    omega
  have size : H.card + L.card = 21 := (card_sdiff_add_card_eq_card lu).trans hu
  have line : (∑ x ∈ H, D.degIn U x) + L.card*6 = 152 := by
    have hh := sum_sdiff (f:=D.degIn U) lu
    rw [sum_congr rfl six,sum_const,smul_eq_mul] at hh
    have hand : (∑ x ∈ U, D.degIn U x) = 2*D.arcsIn U := D.between_self U
    rw [hand,he] at hh
    exact hh
  have hi := sum_le_card_nsmul H (fun x => D.degIn U x) 8 (fun x hx => (low x (sub hx)).2)
  rw [smul_eq_mul] at hi
  have cap (v : V) (hv : v ∈ L) : D.degIn H v ≤ 2 := by
    obtain ⟨a,b,_,hc⟩ := local_bounds ht hn forces_4_15 (lu hv)
    let X := D.nonIn U v
    have hv6 := six v hv
    rw [D.degIn_eq] at hv6
    have hx : X.card = 14 := by unfold X; omega
    have den := h14 X (hn.nonIn (lu hv)) hx
    have hh := Direct.any_vertex D ht hn (lu hv)
    dsimp only at hh
    rw [six v hv,he] at hh
    change 2*D.arcsIn X + 4*X.card + (2*4+1)*6 +
      ((∑ x ∈ D.outIn U v, D.degIn U x) + (∑ x ∈ D.inIn U v, D.degIn U x)) ≤ _ at hh
    have sum : (∑ x ∈ D.nbIn U v, D.degIn U x) =
        (∑ x ∈ D.outIn U v, D.degIn U x) + (∑ x ∈ D.inIn U v, D.degIn U x) := by
      unfold nbIn outIn inIn
      rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      have := D.asymm x v
      unfold Adj
      split_ifs <;> first | omega | tauto
    have aux (x : V) (hx' : x ∈ D.nbIn U v) :
        6 + (if x ∈ H then 1 else 0) ≤ D.degIn U x := by
      have := low x (mem_nbIn.mp hx').1
      split_ifs with h
      · exact seven x h
      · omega
    have inc := sum_le_sum aux
    have eq : (D.nbIn U v).filter (fun x => x ∈ H) = D.nbIn H v := by
      ext x
      simp only [mem_filter,mem_nbIn]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,eq,
      show (D.nbIn U v).card = 6 from six v hv] at inc
    unfold degIn
    omega
  intro v hv
  by_contra! h
  have v6 : D.degIn U v = 6 := by have := low v hv; omega
  have vl : v ∈ L := mem_filter.mpr ⟨hv,v6⟩
  have part : D.degIn H v + D.degIn L v = D.degIn U v := by
    simp only [H,degIn,nbIn,card_filter]
    exact sum_sdiff lu
  have bound : D.degIn L v ≤ L.card := card_le_card (filter_subset _ _)
  have := cap v vl
  exact bloc D ht hn L lu (a:=2) (b:=3) (t:=2) (by decide)
    forces_2_4 forces_3_9 (by omega) (by change 9+2*2 ≤ H.card; omega) cap

private structure Split (U L H : Finset V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn U 5
  hu : U.card = 21
  he : D.arcsIn U = 76
  h12 : ∀ X : Finset V, D.NoIndepIn X 4 → X.card = 12 → 26 ≤ D.arcsIn X
  lu : L ⊆ U
  hh : H = U \ L
  sl : L.card = 16
  sh : H.card = 5
  dl : ∀ v ∈ L, D.degIn U v = 7
  dh : ∀ v ∈ H, D.degIn U v = 8

namespace Split
variable {D} {U L H : Finset V} (P : Split D U L H)
include P

private theorem sub : H ⊆ U := by rw [P.hh]; exact sdiff_subset

private theorem side (v : V) (hv : v ∈ L) :
    D.degIn H v ≤ 2 ∧ ((D.outIn H v).card = 0 ∨ (D.inIn H v).card = 0) := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨ha,hb,_,hc⟩ := local_bounds P.ht P.hn forces_4_15 (P.lu hv)
  have dv := P.dl v hv
  rw [D.degIn_eq] at dv
  have hx : X.card = 13 := by unfold X; have := P.hu; omega
  have nx := P.hn.nonIn (P.lu hv)
  have h33 := density13 D X P.ht nx hx
  have aux (S : Finset V) (su : S ⊆ U) (si : D.IsIndep S) (dis : Disjoint S X) :
      (S.card = 4 → 18 ≤ D.between S X) ∧ (S.card = 3 → 10 ≤ D.between S X) := by
    have hn' := P.hn.mono (union_subset su (D.nonIn_subset U v))
    constructor
    · intro h
      have := lemma2 P.ht si dis (by rw [h]; exact hn')
      omega
    · intro h
      have := cut_near D P.ht si dis (by rw [h]; exact hn') (by rw [h]; exact nx)
      omega
  have line (S : Finset V) (su : S ⊆ U) :
      (∑ x ∈ S, D.degIn U x) = S.card * 7 + (S ∩ H).card := by
    have hw (x : V) (hx' : x ∈ S) : D.degIn U x = 7 + if x ∈ H then 1 else 0 := by
      by_cases h : x ∈ H
      · rw [P.dh x h, ite_eq_left h]
      · have xl : x ∈ L := by
          by_contra no
          exact h (by rw [P.hh]; exact mem_sdiff.mpr ⟨su hx',no⟩)
        rw [P.dl x xl,ite_eq_right h]
    rw [sum_congr rfl hw,sum_add_distrib,sum_const,smul_eq_mul,← card_filter]
    have eq : S.filter (fun x => x ∈ H) = S ∩ H := by ext; simp
    rw [eq]
  have aa : A ∩ H = D.outIn H v := by
    ext x
    simp only [A,mem_inter,mem_outIn]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.sub h.1,h.2⟩,h.1⟩⟩
  have bb : B ∩ H = D.inIn H v := by
    ext x
    simp only [B,mem_inter,mem_inIn]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.sub h.1,h.2⟩,h.1⟩⟩
  obtain ⟨a4,a3⟩ := aux A (D.outIn_subset U v) (isIndep_outIn P.ht U v)
    (D.disjoint_outIn_nonIn U v)
  obtain ⟨b4,b3⟩ := aux B (D.inIn_subset U v) (isIndep_inIn P.ht U v)
    (D.disjoint_inIn_nonIn U v)
  obtain ⟨ea,eb⟩ := cost D (P.lu hv) P.ht
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at ea
  change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) at eb
  rw [P.he,line B (D.inIn_subset U v),bb] at ea
  rw [P.he,line A (D.outIn_subset U v),aa] at eb
  change A.card ≤ 4 at ha
  change B.card ≤ 4 at hb
  change A.card + B.card = 7 at dv
  rw [D.degIn_eq]
  omega

private theorem apart {x y z : V} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ L)
    (hxz : D.Adj x z) (hyz : D.Adj y z) : ¬ D.Adj x y := by
  rcases (P.side z hz).2 with ho | hi
  · have no : ∀ u ∈ H, ¬ D.arc z u := fun u hu h =>
      (card_pos.mpr ⟨u,mem_outIn.mpr ⟨hu,h⟩⟩).ne' ho
    exact fun h => P.ht (D.hasTT_of_in (hxz.resolve_right (no x hx)) (hyz.resolve_right (no y hy)) h)
  · have no : ∀ u ∈ H, ¬ D.arc u z := fun u hu h =>
      (card_pos.mpr ⟨u,mem_inIn.mpr ⟨hu,h⟩⟩).ne' hi
    exact fun h => P.ht (D.hasTT_of_out (hxz.resolve_left (no x hx)) (hyz.resolve_left (no y hy)) h)

private theorem separate : Disjoint L H := by
  rw [P.hh]
  exact disjoint_left.mpr fun _ hl hh => (mem_sdiff.mp hh).2 hl

private theorem pieces (S : Finset V) (su : S ⊆ U) : S = (S ∩ L) ∪ (S ∩ H) := by
  rw [P.hh]
  ext x
  simp only [mem_union,mem_inter,mem_sdiff]
  by_cases xl : x ∈ L
  · exact ⟨fun h => Or.inl ⟨h,xl⟩,fun h => h.elim And.left And.left⟩
  · exact ⟨fun h => Or.inr ⟨h,su h,xl⟩,fun h => h.elim And.left And.left⟩

private theorem separate' (S : Finset V) : Disjoint (S ∩ L) (S ∩ H) :=
  disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right P.separate)

private theorem sums (S : Finset V) (su : S ⊆ U) :
    (∑ x ∈ S, D.degIn U x) = 7*S.card + (S ∩ H).card ∧
    (S ∩ L).card + (S ∩ H).card = S.card := by
  have hc := congrArg Finset.card (P.pieces S su)
  rw [card_union_of_disjoint (P.separate' S)] at hc
  refine ⟨?_,hc.symm⟩
  have ll : ∑ x ∈ S ∩ L, D.degIn U x = (S ∩ L).card*7 := by
    rw [sum_congr rfl fun x hx => P.dl x (mem_inter.mp hx).2,sum_const,smul_eq_mul]
  have hh : ∑ x ∈ S ∩ H, D.degIn U x = (S ∩ H).card*8 := by
    rw [sum_congr rfl fun x hx => P.dh x (mem_inter.mp hx).2,sum_const,smul_eq_mul]
  conv_lhs => rw [P.pieces S su,sum_union (P.separate' S),ll,hh]
  omega

private theorem between_parts {A B : Finset V} (au : A ⊆ U) (bu : B ⊆ U)
    {v : V} (vh : v ∈ H) (aa : ∀ x ∈ A, D.Adj v x) (bb : ∀ x ∈ B, D.Adj v x) :
    D.between A B = D.between (A ∩ L) (B ∩ L) + D.between (A ∩ H) (B ∩ H) := by
  have split (S T : Finset V) (tu : T ⊆ U) :
      D.between S T = D.between S (T ∩ L) + D.between S (T ∩ H) := by
    conv_lhs => rw [P.pieces T tu]
    exact sum_union (P.separate' T)
  have no (S T : Finset V) (sa : ∀ x ∈ S, D.Adj v x) (ta : ∀ x ∈ T, D.Adj v x) :
      D.between (S ∩ L) (T ∩ H) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨xt,xh⟩ := mem_inter.mp hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ys,hyx⟩ := mem_nbIn.mp hy
    obtain ⟨ys,yl⟩ := mem_inter.mp ys
    exact P.apart vh xh yl (sa y ys) ((D.adj_comm _ _).mp hyx) (ta x xt)
  rw [split A B bu,symm D A (B ∩ L),symm D A (B ∩ H),split _ A au,split (B ∩ H) A au,
    no B A bb aa,symm D (B ∩ H) (A ∩ L),no A B aa bb,symm D (B ∩ L) (A ∩ L),
    symm D (B ∩ H) (A ∩ H),add_zero,zero_add]

/-- El número de triángulos que contienen a v es al menos seis más
el número de vecinos de grado ocho que tiene v. -/
private theorem triangles {v : V} (vh : v ∈ H) :
    let A := D.outIn U v
    let B := D.inIn U v
    let AL := A ∩ L
    let BL := B ∩ L
    let AH := A ∩ H
    let BH := B ∩ H
    AL.card + AH.card = 4 ∧ BL.card + BH.card = 4 ∧
    AH.card + BH.card = D.degIn H v ∧
    6 + D.degIn H v ≤ D.between AL BL + D.between AH BH := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  have vu := P.sub vh
  obtain ⟨ha,hb,_,hc⟩ := local_bounds P.ht P.hn forces_4_15 vu
  have dv := P.dh v vh
  rw [D.degIn_eq] at dv
  have ax : A.card = 4 := by unfold A; omega
  have bx : B.card = 4 := by unfold B; omega
  have hx : X.card = 12 := by unfold X; have := P.hu; omega
  have den := P.h12 X (P.hn.nonIn vu) hx
  have au : A ⊆ U := D.outIn_subset U v
  have bu : B ⊆ U := D.inIn_subset U v
  obtain ⟨la,ac⟩ := P.sums A au
  obtain ⟨lb,bc⟩ := P.sums B bu
  have dh : (A ∩ H).card + (B ∩ H).card = D.degIn H v := by
    have aa : A ∩ H = D.outIn H v := by
      ext x
      simp only [A,mem_inter,mem_outIn]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.sub h.1,h.2⟩,h.1⟩⟩
    have bb : B ∩ H = D.inIn H v := by
      ext x
      simp only [B,mem_inter,mem_inIn]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.sub h.1,h.2⟩,h.1⟩⟩
    rw [aa,bb,D.degIn_eq]
  refine ⟨ac.trans ax,bc.trans bx,dh,?_⟩
  have lim (x : V) (xa : x ∈ A) :
      D.degIn U x ≤ 1 + D.degIn X x + D.degIn B x := by
    have sub : D.nbIn U x ⊆ insert v (D.nbIn X x ∪ D.nbIn B x) := by
      intro y hy
      obtain ⟨yu,hyx⟩ := mem_nbIn.mp hy
      by_cases ye : y = v
      · exact mem_insert.mpr (Or.inl ye)
      apply mem_insert_of_mem
      by_cases yb : D.arc y v
      · exact mem_union_right _ (mem_nbIn.mpr ⟨mem_inIn.mpr ⟨yu,yb⟩,hyx⟩)
      have ya : ¬ D.arc v y := fun q =>
        P.ht (D.hasTT_of_out q (mem_outIn.mp xa).2 hyx)
      exact mem_union_left _ (mem_nbIn.mpr
        ⟨mem_nonIn.mpr ⟨yu,ye,fun h => h.elim yb ya⟩,hyx⟩)
    have h1 := card_le_card sub
    have h2 := card_insert_le v (D.nbIn X x ∪ D.nbIn B x)
    have h3 := card_union_le (D.nbIn X x) (D.nbIn B x)
    unfold degIn
    omega
  have lo := sum_le_sum lim
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at lo
  change (∑ x ∈ A, D.degIn U x) ≤ A.card + D.between X A + D.between B A at lo
  rw [symm D X A,symm D B A] at lo
  have e := (cost D vu P.ht).1
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at e
  have cut := P.between_parts au bu vh (fun x hx' => Or.inl (mem_outIn.mp hx').2)
    (fun x hx' => Or.inr (mem_inIn.mp hx').2)
  change 6 + D.degIn H v ≤ D.between (A ∩ L) (B ∩ L) + D.between (A ∩ H) (B ∩ H)
  have := P.he
  omega

omit P in
private theorem bound {S T : Finset V} :
    D.between S T ≤ S.card*T.card := by
  rw [Nat.mul_comm,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ _ => card_le_card (filter_subset _ _)

omit P in
private theorem arith (a b c d : ℕ) (u : c + a = 4) (v : d + b = 4)
    (w : a + b ≤ 4) (h : 6 + (a+b) ≤ c*d + a*b) : a+b ≤ 2 := by
  have hc : c = 4-a := by omega
  rw [hc] at h
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> norm_num at h <;> omega

private theorem two (v : V) (vh : v ∈ H) : D.degIn H v ≤ 2 := by
  obtain ⟨ac,bc,dh,tri⟩ := P.triangles vh
  have hv : D.degIn H v ≤ 4 := by
    have sub : D.nbIn H v ⊆ H.erase v := by
      intro x hx
      obtain ⟨xh,hxv⟩ := mem_nbIn.mp hx
      exact mem_erase.mpr ⟨fun h => D.not_adj_self v (h ▸ hxv),xh⟩
    have h := card_le_card sub
    rw [card_erase_of_mem vh,P.sh] at h
    exact h
  rw [← dh] at hv tri ⊢
  exact arith _ _ _ _ ac bc hv (tri.trans (Nat.add_le_add bound bound))

private theorem noThree {x y z : V} (xh : x ∈ H) (yh : y ∈ H) (zh : z ∈ H)
    (xy : D.Adj x y) (xz : D.Adj x z) : ¬ D.Adj y z := by
  intro yz
  have six (w : V) (wh : w ∈ H) : 6 ≤ (D.nbIn L w).card := by
    have eq : D.degIn H w + D.degIn L w = D.degIn U w := by
      rw [P.hh]
      simp only [degIn, nbIn, card_filter]
      exact sum_sdiff P.lu
    have h1 := P.two w wh
    have h2 := P.dh w wh
    change 6 ≤ D.degIn L w
    omega
  have dis {a b : V} (ah : a ∈ H) (bh : b ∈ H) (ab : D.Adj a b) :
      Disjoint (D.nbIn L a) (D.nbIn L b) := by
    refine disjoint_left.mpr fun w wa wb => ?_
    obtain ⟨wl,hwa⟩ := mem_nbIn.mp wa
    exact P.apart ah bh wl ((D.adj_comm w a).mp hwa)
      ((D.adj_comm w b).mp (mem_nbIn.mp wb).2) ab
  have sub : D.nbIn L x ∪ D.nbIn L y ∪ D.nbIn L z ⊆ L :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have size := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis xh zh xz,dis yh zh yz⟩),
    card_union_of_disjoint (dis xh yh xy),P.sl] at size
  have h1 := six x xh
  have h2 := six y yh
  have h3 := six z zh
  omega

/-- Dos vértices no adyacentes de grado siete tienen a lo sumo tres vecinos
comunes. Entre sus no vecinos comunes no puede haber tres independientes. -/
private theorem common {x y : V} (xl : x ∈ L) (yl : y ∈ L) (ne : x ≠ y)
    (na : ¬ D.Adj y x) {C : Finset V} (cx : C ⊆ D.nbIn U x) (cy : C ⊆ D.nbIn U y) :
    C.card ≤ 3 := by
  let X := D.nonIn U x
  have yu := P.lu yl
  have xu := P.lu xl
  have yx : y ∈ X := mem_nonIn.mpr ⟨yu,ne.symm,na⟩
  have nx := P.hn.nonIn xu
  obtain ⟨_,_,n,c⟩ := local_bounds P.ht nx forces_3_9 yx
  have m : X.card = 13 := by
    have e := D.card_eq_of_mem xu
    have d := P.dl x xl
    rw [D.degIn_eq] at d
    have := P.hu
    unfold X
    omega
  have low : 4 ≤ (D.nbIn X y).card := by
    change 4 ≤ D.degIn X y
    rw [D.degIn_eq]
    unfold X at m ⊢
    omega
  have dis : Disjoint C (D.nbIn X y) := disjoint_left.mpr fun w wc wy =>
    (mem_nonIn.mp (mem_nbIn.mp wy).1).2.2 (mem_nbIn.mp (cx wc)).2
  have sub : C ∪ D.nbIn X y ⊆ D.nbIn U y :=
    union_subset cy (filter_subset_filter _ (D.nonIn_subset U x))
  have hi := card_le_card sub
  rw [card_union_of_disjoint dis,show (D.nbIn U y).card = 7 from P.dl y yl] at hi
  omega

/-- Si al menos tres vértices de B son de grado siete, dos vecinos de
grado siete de un mismo lado no pueden ver a todos esos vértices. -/
private theorem few {A B : Finset V} {v : V} (vh : v ∈ H) (al : A ⊆ L) (bl : B ⊆ L)
    (ai : D.IsIndep A) (adj : ∀ x ∈ A, D.Adj v x) (three : 3 ≤ B.card) :
    D.between A B ≤ A.card*(B.card-1)+1 := by
  let F := A.filter fun x => D.degIn B x = B.card
  have full (x : V) (xf : x ∈ F) : insert v B ⊆ D.nbIn U x := by
    obtain ⟨xa,eq⟩ := mem_filter.mp xf
    have sub : B ⊆ D.nbIn B x := by
      rw [eq_of_subset_of_card_le (show D.nbIn B x ⊆ B from filter_subset _ _) eq.ge]
    exact insert_subset (mem_nbIn.mpr ⟨P.sub vh,adj x xa⟩)
      (sub.trans (filter_subset_filter _ (bl.trans P.lu)))
  have cap : F.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y xf yf
    by_contra ne
    have xa := (mem_filter.mp xf).1
    have ya := (mem_filter.mp yf).1
    have ne' : ¬ D.Adj y x := fun h => h.elim (ai y ya x xa) (ai x xa y ya)
    have h := P.common (al xa) (al ya) ne ne' (full x xf) (full y yf)
    have nv : v ∉ B := fun hv => disjoint_left.mp P.separate (bl hv) vh
    rw [card_insert_of_notMem nv] at h
    omega
  have h (x : V) (_ : x ∈ A) :
      D.degIn B x ≤ B.card - 1 + if D.degIn B x = B.card then 1 else 0 := by
    have h1 : D.degIn B x ≤ B.card := card_le_card (filter_subset _ _)
    split_ifs <;> omega
  have line := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at line
  change D.between B A ≤ A.card*(B.card-1)+F.card at line
  rw [symm] at line
  omega

private theorem one (v : V) (vh : v ∈ H) : D.degIn H v ≤ 1 := by
  let A := D.outIn U v
  let B := D.inIn U v
  let AL := A ∩ L
  let AH := A ∩ H
  let BL := B ∩ L
  let BH := B ∩ H
  obtain ⟨ac,bc,dh,tri⟩ := P.triangles vh
  change AL.card + AH.card = 4 at ac
  change BL.card + BH.card = 4 at bc
  change AH.card + BH.card = D.degIn H v at dh
  change 6 + D.degIn H v ≤ D.between AL BL + D.between AH BH at tri
  have zero : D.between AH BH = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨xb,xh⟩ := mem_inter.mp hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ya,hyx⟩ := mem_nbIn.mp hy
    obtain ⟨ya,yh⟩ := mem_inter.mp ya
    exact P.noThree vh yh xh (Or.inl (mem_outIn.mp ya).2)
      (Or.inr (mem_inIn.mp xb).2) hyx
  have two := P.two v vh
  by_contra! h
  have e : D.degIn H v = 2 := by omega
  have eight : 8 ≤ D.between AL BL := by omega
  by_cases large : 3 ≤ BL.card
  · have f := P.few vh (show AL ⊆ L from inter_subset_right)
      (show BL ⊆ L from inter_subset_right)
      ((isIndep_outIn P.ht U v).mono inter_subset_left)
      (fun x hx => Or.inl (mem_outIn.mp (mem_inter.mp hx).1).2) large
    rcases (show BL.card = 3 ∨ BL.card = 4 by omega) with hb|hb <;> rw [hb] at f <;> omega
  have f := P.few vh (show BL ⊆ L from inter_subset_right)
    (show AL ⊆ L from inter_subset_right)
    ((isIndep_inIn P.ht U v).mono inter_subset_left)
    (fun x hx => Or.inr (mem_inIn.mp (mem_inter.mp hx).1).2) (by omega)
  rw [symm,show AL.card = 4 by omega] at f
  omega

private theorem contradiction : False := by
  have hi : D.between H L ≤ L.card • 2 :=
    sum_le_card_nsmul _ _ _ fun v hv => (P.side v hv).1
  have lo : H.card • 7 ≤ D.between L H := by
    apply card_nsmul_le_sum
    intro v hv
    have split : D.degIn H v + D.degIn L v = D.degIn U v := by
      rw [P.hh]
      simp only [degIn, nbIn, card_filter]
      exact sum_sdiff P.lu
    have := P.one v hv
    have := P.dh v hv
    omega
  rw [symm D H L,smul_eq_mul,P.sl] at hi
  rw [smul_eq_mul,P.sh] at lo
  omega

end Split

end SeventySeven

/-- La rigidez de las aristas entre los grados siete y ocho impone 77 arcos. -/
theorem extra77 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 21)
    (hf : ∀ X : Finset V, D.NoIndepIn X 4 →
      ((X.card = 12 → 26 ≤ D.arcsIn X) ∧ (X.card = 14 → 42 ≤ D.arcsIn X))) :
    77 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U = 76 := by have := mejora21 D U ht hn hu; omega
  have minU := SeventySeven.min21 D ht hn hu he fun X nx => (hf X nx).2
  let L := U.filter fun x => D.degIn U x = 7
  let H := U \ L
  have lu : L ⊆ U := filter_subset _ _
  have sub : H ⊆ U := sdiff_subset
  have dl (x : V) (hx : x ∈ L) : D.degIn U x = 7 := (mem_filter.mp hx).2
  have dh (x : V) (hx : x ∈ H) : D.degIn U x = 8 := by
    obtain ⟨a,b,_⟩ := local_bounds ht hn forces_4_15 (sub hx)
    have h1 := minU x (sub hx)
    have h2 := D.degIn_eq U x
    have ne : D.degIn U x ≠ 7 := fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,h'⟩)
    omega
  have size : H.card + L.card = 21 := (card_sdiff_add_card_eq_card lu).trans hu
  have sum : H.card*8 + L.card*7 = 152 := by
    have hh : (∑ x ∈ H, D.degIn U x) + (∑ x ∈ L, D.degIn U x) = 2*D.arcsIn U :=
      (sum_sdiff (f:=D.degIn U) lu).trans (D.between_self U)
    rw [sum_congr rfl dh,sum_congr rfl dl,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,he] at hh
    exact hh
  have P : SeventySeven.Split D U L H :=
    ⟨ht,hn,hu,he,fun X nx => (hf X nx).1,lu,rfl,by omega,by omega,dl,dh⟩
  exact P.contradiction

end K63.Puro

#print axioms K63.Puro.extra77
