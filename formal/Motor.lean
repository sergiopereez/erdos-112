import Quadratic

/-! Una recurrencia en la que se examinan por separado los vértices
de grado mínimo y máximo. Las tablas solo contienen cotas numéricas
y cada entrada se verifica mediante reducción en el kernel. -/

namespace K63.Puro
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

/-- Corte universal para cualquier tamaño de lado, usando r = p−a. -/
def cut (p m a : ℕ) : ℕ := 2*m - 2*p*(p-a+1)

theorem cut_le {p : ℕ} {S X : Finset V} (hTT : ¬ D.HasTT)
    (hs : D.IsIndep S) (hd : Disjoint S X) (hno : D.NoIndepIn (S ∪ X) (p+1))
    (hX : D.NoIndepIn X p) :
    cut p X.card S.card ≤ D.between S X := by
  have hc := hno.card_lt (show S ⊆ S ∪ X from Finset.subset_union_left) hs
  have h := K63.Direct.wide_cut D hTT hs hd hno hX (by omega : S.card + (p-S.card) = p)
  unfold cut
  omega

/-- Tabla de mínimos de arcos para todos los subconjuntos de un grafo sin TT. -/
def Valid (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} (D : OGraph V) (U : Finset V), ¬ D.HasTT → D.NoIndepIn U p →
    f U.card ≤ D.arcsIn U

/-- El vértice de grado mínimo d tiene a salidas y b entradas.
El núcleo de no vecinos tiene tamaño N−1−d. -/
def Test (p K N L : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a b : Fin (p + 1),
    let d := a.val + b.val
    let m := N - (1 + d)
    N ≤ d + K → 2 * L ≤ N * d + 1 ∨
      L ≤ f m + a.val + cut p m a.val + b.val * d ∨
      L ≤ f m + b.val + cut p m b.val + a.val * d

theorem advance {p K N L : ℕ} {f : ℕ → ℕ}
    (hK : Forces p K) (hF : Valid p f) (hN : 0 < N) (test : Test p K N L f)
    (U : Finset V) (hTT : ¬ D.HasTT) (hno : D.NoIndepIn U (p + 1))
    (hcard : U.card = N) : L ≤ D.arcsIn U := by
  have hex : ∃ t, ∃ v ∈ U, D.degIn U v = t := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact ⟨_,v,hv,rfl⟩
  obtain ⟨v,hv,hv'⟩ := Nat.find_spec hex
  have hmin (w : V) (hw : w ∈ U) : D.degIn U v ≤ D.degIn U w := by
    rw [hv']
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨ha,hb,hx,he⟩ := local_bounds hTT hno hK hv
  change A.card ≤ p at ha
  change B.card ≤ p at hb
  change X.card < K at hx
  change U.card = 1 + A.card + B.card + X.card at he
  have hea : D.degIn U v = A.card + B.card := D.degIn_eq U v
  have hm : N - (1 + (A.card + B.card)) = X.card := by omega
  have t := test ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp; omega)
  dsimp only at t
  rw [hm] at t
  have low (S : Finset V) (hs : S ⊆ U) :
      S.card * (A.card + B.card) ≤ ∑ u ∈ S, D.degIn U u := by
    rw [← hea, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun u hu => hmin u (hs hu)
  rcases t with h|h|h
  · have hh := low U (Finset.Subset.refl _)
    rw [hcard] at hh
    change N * (A.card + B.card) ≤ D.between U U at hh
    rw [D.between_self] at hh
    omega
  · have hc := (cost D hv hTT).1
    have h1 := hF D X hTT (hno.nonIn hv)
    have h2 := cut_le D hTT (isIndep_outIn hTT U v) (D.disjoint_outIn_nonIn U v)
      (hno.mono (Finset.union_subset (D.outIn_subset U v) (D.nonIn_subset U v))) (hno.nonIn hv)
    have h3 := low B (D.inIn_subset U v)
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h1 _) h2) h3) hc.ge
      |>.trans' h
  · have hc := (cost D hv hTT).2
    have h1 := hF D X hTT (hno.nonIn hv)
    have h2 := cut_le D hTT (isIndep_inIn hTT U v) (D.disjoint_inIn_nonIn U v)
      (hno.mono (Finset.union_subset (D.inIn_subset U v) (D.nonIn_subset U v))) (hno.nonIn hv)
    have h3 := low A (D.outIn_subset U v)
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h1 _) h2) h3) hc.ge
      |>.trans' h


def Upper (p K N : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a b : Fin (p+1),
    let d := a.val+b.val
    let m := N - (1+d)
    N ≤ d + K → m*d < 2*f m + cut p m a.val + cut p m b.val

theorem ceiling {p K N : ℕ} {f : ℕ → ℕ}
    (hK : Forces p K) (hF : Valid p f) (hN : 0 < N) (test : Upper p K N f) :
    Forces (p+1) N := by
  refine forces_of_false fun G ht hn => ?_
  have hex : ∃ t, ∃ v : Fin N, N - G.degIn univ v = t := ⟨_,⟨0,hN⟩,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec hex
  let A := G.outIn univ v
  let B := G.inIn univ v
  let X := G.nonIn univ v
  have maxd (u : Fin N) : G.degIn univ u ≤ G.degIn univ v := by
    have h := Nat.find_min' hex (m := N - G.degIn univ u) ⟨u,rfl⟩
    have hle : G.degIn univ u ≤ N := by
      simpa only [degIn,card_univ,Fintype.card_fin] using
        (Finset.card_le_card (show G.nbIn univ u ⊆ univ from subset_univ _))
    omega
  obtain ⟨ha,hb,hx,he⟩ := local_bounds ht hn hK (mem_univ v)
  rw [card_univ,Fintype.card_fin] at he
  change A.card ≤ p at ha
  change B.card ≤ p at hb
  change X.card < K at hx
  change N = 1 + A.card + B.card + X.card at he
  have hm : N - (1 + (A.card + B.card)) = X.card := by omega
  have t := test ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp; omega)
  dsimp only at t
  rw [hm] at t
  have hsum : ∑ y ∈ X, G.degIn univ y ≤ X.card * G.degIn univ v := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul X (G.degIn univ)
      (G.degIn univ v) (fun y _ => maxd y)
  unfold X at hsum
  rw [G.sum_degIn_nonIn,G.between_self,G.degIn_eq] at hsum
  change G.between A X + G.between B X + 2 * G.arcsIn X ≤ X.card * (A.card+B.card) at hsum
  have h6 : G.NoIndepIn X p := hn.nonIn (mem_univ v)
  have heX := hF G X ht h6
  have hA : cut p X.card A.card ≤ G.between A X :=
    cut_le G ht (isIndep_outIn ht _ _) (G.disjoint_outIn_nonIn univ v)
      (hn.mono (subset_univ _)) h6
  have hB : cut p X.card B.card ≤ G.between B X :=
    cut_le G ht (isIndep_inIn ht _ _) (G.disjoint_inIn_nonIn univ v)
      (hn.mono (subset_univ _)) h6
  omega

end K63.Puro
