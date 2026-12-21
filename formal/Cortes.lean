/- El corte de tamaño p−1 se debe también a Y. Shmalo, Zenodo 24729867. -/
/-
  Argumento directo, sin clasificaciones externas. Los lemas iniciales de
  partición y de extensión proceden de Ocho.lean y se usan en cualquier orden.
-/
import K63.Small
import Paso

namespace K63.Puro
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

theorem symm (A B : Finset V) : D.between A B = D.between B A := by
  simp only [between, degIn, nbIn, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    simp [D.adj_comm x y]

private theorem split {U : Finset V} {v : V} (hv : v ∈ U) (f : V → ℕ) :
    (∑ u ∈ U, f u) = f v + (∑ u ∈ D.outIn U v, f u) +
        (∑ u ∈ D.inIn U v, f u) + (∑ u ∈ D.nonIn U v, f u) := by
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Finset.sum_singleton f v, ← show (U.filter fun u => u = v) = {v} by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨And.right, fun h => ⟨h.symm ▸ hv,h⟩⟩]
  simp only [outIn, inIn, nonIn, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := D.asymm u v
  have hi := D.irrefl v
  by_cases h0 : u = v
  · subst u; simp [hi]
  · by_cases h2 : D.arc u v <;> by_cases h3 : D.arc v u <;> simp_all [Adj]

theorem cost {U : Finset V} {v : V} (hv : v ∈ U) (hTT : ¬ D.HasTT) :
    let A := D.outIn U v
    let B := D.inIn U v
    let X := D.nonIn U v
    D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) ∧
    D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) ∧
    D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x)
  have he := D.between_self U
  unfold between at he
  rw [split D hv, D.sum_degIn_nonIn, D.between_self, D.degIn_eq] at he
  have part (S : Finset V) (hs : ∀ x ∈ S, D.Adj x v) :
      ∑ x ∈ S, D.degIn U x = S.card + D.between S A + D.between S B + D.between S X := by
    have hvS : D.degIn S v = S.card := by
      unfold degIn nbIn; rw [Finset.filter_true_of_mem hs]
    change D.between U S = _
    rw [symm D U]
    unfold between
    rw [split D hv,hvS]
  have ha := part A (fun x hx => Or.inr (mem_outIn.mp hx).2)
  have hb := part B (fun x hx => Or.inl (mem_inIn.mp hx).2)
  have hzero (S : Finset V) (hs : D.IsIndep S) : D.between S S = 0 := by
    rw [D.between_self]
    have hh : D.arcsIn S = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
        exact hs _ h1 _ h2 hp
    omega
  rw [hzero A (isIndep_outIn hTT U v)] at ha
  rw [hzero B (isIndep_inIn hTT U v), symm D B A] at hb
  change A.card + B.card + (∑ u ∈ A, D.degIn U u) +
    (∑ u ∈ B, D.degIn U u) +
    (D.between A X + D.between B X + 2 * D.arcsIn X) = _ at he
  constructor <;> omega


/-- Si |S| es una unidad menor que el máximo y S toca cada punto de X,
cada s tiene a lo sumo dos privados por sentido. -/
theorem private_cut {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (S.card+2))
    (hpos : ∀ y ∈ X, 1 ≤ D.degIn S y) :
    2*X.card ≤ D.between S X + 4*S.card := by
  let P (s : V) := X.filter fun y => D.degIn S y = 1 ∧ D.Adj s y
  have bound (s : V) (hs : s ∈ S) {T : Finset V} (hT : T ⊆ P s)
      (hInd : D.IsIndep T) : T.card ≤ 2 := by
    have hTX : T ⊆ X := hT.trans (filter_subset _ _)
    have hdis := Finset.disjoint_of_subset_left (erase_subset s S)
      (Finset.disjoint_of_subset_right hTX hd)
    have no : ∀ a ∈ S.erase s, ∀ b ∈ T, ¬ D.Adj a b := by
      intro a ha b hb hab
      obtain ⟨hne,hsa⟩ := mem_erase.mp ha
      obtain ⟨_,h1,hsb⟩ := mem_filter.mp (hT hb)
      obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h1
      have hqa : a ∈ D.nbIn S b := mem_nbIn.mpr ⟨hsa,hab⟩
      have hqs : s ∈ D.nbIn S b := mem_nbIn.mpr ⟨hs,hsb⟩
      rw [hq,mem_singleton] at hqa hqs
      exact hne (hqa.trans hqs.symm)
    have hst : D.IsIndep (S.erase s ∪ T) := by
      intro a ha b hb hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
      · exact no a ha b hb (Or.inl hab)
      · exact no b hb a ha (Or.inr hab)
      · exact hInd a ha b hb hab
    have hc := hn.card_lt (Finset.union_subset_union (erase_subset s S) hTX) hst
    rw [card_union_of_disjoint hdis,card_erase_of_mem hs] at hc
    omega
  have hP (s : V) (hs : s ∈ S) : (P s).card ≤ 4 := by
    have a := bound s hs (D.outIn_subset (P s) s) (isIndep_outIn ht _ _)
    have b := bound s hs (D.inIn_subset (P s) s) (isIndep_inIn ht _ _)
    have heq : D.degIn (P s) s = (P s).card := by
      unfold degIn nbIn
      rw [filter_true_of_mem]
      exact fun y hy => (D.adj_comm s y).mp (mem_filter.mp hy).2.2
    rw [D.degIn_eq] at heq
    omega
  have hone : (X.filter fun y => D.degIn S y = 1).card ≤ 4 * S.card := by
    have hsub : (X.filter fun y => D.degIn S y = 1) ⊆ S.biUnion P := by
      intro y hy
      obtain ⟨hyI, hy1⟩ := Finset.mem_filter.1 hy
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hy1
      have ha' : a ∈ D.nbIn S y := by rw [ha]; exact Finset.mem_singleton_self a
      exact Finset.mem_biUnion.2
        ⟨a, (mem_nbIn.1 ha').1, Finset.mem_filter.2 ⟨hyI, hy1, (mem_nbIn.1 ha').2⟩⟩
    calc (X.filter fun y => D.degIn S y = 1).card
        ≤ (S.biUnion P).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ S, (P s).card := Finset.card_biUnion_le
      _ ≤ S.card • 4 := Finset.sum_le_card_nsmul _ _ _ hP
      _ = 4 * S.card := by rw [smul_eq_mul, mul_comm]
  -- count: a vertex of `I` with not exactly one neighbour in `S` has at least two
  have hsum : X.card • 2 ≤ ∑ y ∈ X, (D.degIn S y + if D.degIn S y = 1 then 1 else 0) :=
    Finset.card_nsmul_le_sum _ _ _ fun y hy => by
      have := hpos y hy
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, smul_eq_mul] at hsum
  unfold between
  omega

/-- Se amplía S con un único vértice sin contacto. Si no lo hay,
la cota obtenida de los privados es aún más fuerte. -/
theorem cut_near {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (S.card+2))
    (hx : D.NoIndepIn X (S.card+1)) :
    2*X.card ≤ D.between S X + 4*(S.card+1) := by
  by_cases hpos : ∀ y ∈ X, 1 ≤ D.degIn S y
  · have := private_cut D ht hi hd hn hpos
    omega
  push Not at hpos
  obtain ⟨y,hy,hz⟩ := hpos
  have hsy : ∀ s ∈ S, ¬ D.Adj s y := by
    intro s hs hadj
    have hh : s ∈ D.nbIn S y := mem_nbIn.mpr ⟨hs,hadj⟩
    have hc := Finset.card_pos.mpr (show (D.nbIn S y).Nonempty from ⟨_,hh⟩)
    unfold degIn at hz
    omega
  have hyS := Finset.disjoint_right.mp hd hy
  have hdis : Disjoint (insert y S) (X.erase y) := by
    simp only [disjoint_left,mem_insert,mem_erase]
    rintro u (rfl|h) hu
    · exact hu.1 rfl
    · exact disjoint_left.mp hd h hu.2
  have hc := card_insert_of_notMem hyS
  have hcut := lemma2 ht (isIndep_insert hi hsy) hdis (by
    rw [hc]
    apply hn.mono
    intro u hu
    simp only [mem_union,mem_insert,mem_erase] at hu ⊢
    rcases hu with (rfl|h)|h
    · exact Or.inr hy
    · exact Or.inl h
    · exact Or.inr h.2)
  rw [hc,card_erase_of_mem hy] at hcut
  have dd : D.degIn X y ≤ 2*S.card := by
    have a := hx.card_lt (D.outIn_subset X y) (isIndep_outIn ht _ _)
    have b := hx.card_lt (D.inIn_subset X y) (isIndep_inIn ht _ _)
    rw [D.degIn_eq]
    omega
  have he : D.between (insert y S) (X.erase y) ≤ D.between S X + D.degIn X y := by
    rw [symm D (insert y S),symm D S]
    unfold between
    rw [sum_insert hyS,add_comm]
    have mono : ∀ u, D.degIn (X.erase y) u ≤ D.degIn X u :=
      fun u => card_le_card (filter_subset_filter _ (erase_subset _ _))
    exact Nat.add_le_add (sum_le_sum fun u _ => mono u) (mono y)
  have := card_pos.mpr (show X.Nonempty from ⟨_,hy⟩)
  omega

end K63.Puro

#print axioms K63.Puro.cut_near
