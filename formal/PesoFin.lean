import Peso
namespace K63.Peso
open Finset OGraph Puro Direct
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 1500000

def Base (p d m : ℕ) (f : ℕ → ℕ) := 2*f m+4*m+(2*p+1)*d+d*d

theorem limit {U : Finset V} {p d : ℕ} {f : ℕ → ℕ}
    (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p+1)) (hF : Valid p f)
    (hmin : ∀ y ∈ U, d ≤ D.degIn U y) (x : V) (hx : x ∈ U) (hd : D.degIn U x = d) :
    Base p d (U.card-(1+d)) f + (∑ y ∈ D.nbIn U x, (D.degIn U y - d)) ≤
      2*D.arcsIn U + 4*p*(p+1) := by
  have sum : (∑ y ∈ D.nbIn U x, D.degIn U y) =
      (∑ y ∈ D.outIn U x, D.degIn U y) + (∑ y ∈ D.inIn U x, D.degIn U y) := by
    unfold nbIn outIn inIn
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have := D.asymm x y
    unfold Adj
    split_ifs <;> first | omega | tauto
  have hw := sum_congr (s₁:=D.nbIn U x) (s₂:=D.nbIn U x) rfl (fun y hy =>
    Nat.sub_add_cancel (hmin y (mem_nbIn.mp hy).1))
  have card : (D.nbIn U x).card = d := hd
  rw [sum_add_distrib,sum_const,smul_eq_mul,card,sum] at hw
  have h := any_vertex D ht hn hx
  dsimp only at h
  have hm : U.card-(1+d) = (D.nonIn U x).card := by
    have := D.card_eq_of_mem hx
    rw [D.degIn_eq] at hd
    omega
  unfold Base
  rw [hm]
  rw [hd,← hw] at h
  have he := hF D _ ht (hn.nonIn hx)
  linarith only [h,he]

/-- Las tres obstrucciones en el supuesto 2E ≤ M, para cada valor de r. -/
def Reject (p d N m M : ℕ) (f K : ℕ → ℕ) : Prop :=
  let t := M+4*p*(p+1)-Base p d m f
  ∀ r : Fin (p+1), 1 ≤ r.val →
    2*r.val+t < d ∨
    (r.val < p ∧ K (r.val+1)+K (p+1-r.val)+r.val*t < N+2) ∨
    N*d + r.val*t + (K (p+1-r.val)-1)*(2*p-d) < M

theorem forbid {p d N m M : ℕ} {f K : ℕ → ℕ}
    (test : Reject p d N m M f K)
    (hK : ∀ i, 1 ≤ i → i ≤ p → Forces i (K i)) (hF : Valid p f)
    {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p+1))
    (hcard : U.card = N) (hm : N-(1+d)=m)
    (v : V) (hv : v ∈ U) (hd : D.degIn U v = d)
    (hmin : ∀ y ∈ U, d ≤ D.degIn U y) (he : 2*D.arcsIn U ≤ M) : False := by
  let t := 2*D.arcsIn U + 4*p*(p+1) - Base p d m f
  let t' := M + 4*p*(p+1) - Base p d m f
  have hlim := limit D ht hn hF hmin
  have top (x : V) (hx : x ∈ U) (h : D.degIn U x = d) :
      ∑ y ∈ D.nbIn U x, (D.degIn U y - d) ≤ t := by
    have z := hlim x hx h
    rw [hcard,hm] at z
    unfold t
    omega
  obtain ⟨r,hr,hp,hnbr,hs,hw⟩ := weighted D U ht hn hK v hv hd hmin top
  rw [hcard] at hw hs
  have hh : t + (M - 2*D.arcsIn U) ≤ t' := by
    have z := hlim v hv hd
    rw [hcard,hm] at z
    unfold t t'
    omega
  have le : r*t + (M - 2*D.arcsIn U) ≤ r*t' := by
    have z := Nat.mul_le_mul_left r hh
    rw [Nat.mul_add] at z
    have y := Nat.mul_le_mul_right (M - 2*D.arcsIn U) hr
    omega
  have key := test ⟨r,by omega⟩ hr
  change 2*r+t' < d ∨
    (r < p ∧ K (r+1)+K (p+1-r)+r*t' < N+2) ∨
    N*d + r*t' + (K (p+1-r)-1)*(2*p-d) < M at key
  rcases key with h | ⟨h,h'⟩ | h
  · omega
  · have := hs h
    omega
  · omega

/-- El vértice de grado mínimo d tiene a salidas y b entradas.
El núcleo de no vecinos tiene tamaño N−1−d. -/
def TestW (p N L : ℕ) (K f : ℕ → ℕ) : Prop :=
  ∀ a b : Fin (p + 1),
    let d := a.val + b.val
    let m := N - (1 + d)
    N ≤ d + K p → 2 * L ≤ N * d + 1 ∨
      L ≤ f m + a.val + cut p m a.val + b.val * d ∨
      L ≤ f m + b.val + cut p m b.val + a.val * d ∨
      Reject p d N m (2*L-2) f K

theorem advanceW {p N L : ℕ} {K f : ℕ → ℕ}
    (hp : 1 ≤ p) (hK : ∀ i, 1 ≤ i → i ≤ p → Forces i (K i)) (hF : Valid p f) (hN : 0 < N) (test : TestW p N L K f)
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
  obtain ⟨ha,hb,hx,he⟩ := local_bounds hTT hno (hK p hp le_rfl) hv
  change A.card ≤ p at ha
  change B.card ≤ p at hb
  change X.card < K p at hx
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
  rcases t with h|h|h|h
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
  · by_contra! hbad
    exact forbid D h hK hF hTT hno hcard hm v hv hea
      (fun x hx => hea ▸ hmin x hx) (by omega)

end K63.Peso
#print axioms K63.Peso.advanceW
