import K63.Lemmas
namespace Erdos112.Fijos
open K63 OGraph Finset
open scoped Classical
variable {V : Type} (D : OGraph V) (F : Finset V)

def Pequeno (X : Finset V) : Prop := ∀ y ∈ X, D.degIn X y ≤ 2

def TrianguloYHoja (X : Finset V) : Prop :=
  (∃ T ⊆ X, T.card = 3 ∧ ∀ t ∈ T, D.degIn T t = 2) ∧
  ∃ y ∈ X, D.degIn X y = 1

theorem faltaArista (ht : ¬ D.HasTT) (lo : 4 ≤ F.card) :
    ∃ x ∈ F, 0 < (D.nonIn F x).card := by
  by_contra! h
  have adj {x y : V} (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) : D.Adj x y := by
    by_contra n
    have := card_pos.mpr (show (D.nonIn F y).Nonempty from
      ⟨x,mem_nonIn.mpr ⟨hx,ne,n⟩⟩)
    exact (not_lt.mpr (h y hy)) this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ :=
    two_lt_card_iff.mp (show 2 < (F.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨ax,af⟩ := mem_erase.mp ha
  obtain ⟨bx,bf⟩ := mem_erase.mp hb
  obtain ⟨cx,cf⟩ := mem_erase.mp hc
  exact ht (D.hasTT_of_four (adj af bf ab) (adj af cf ac) (adj af hx ax)
    (adj bf cf bc) (adj bf hx bx) (adj cf hx cx))

/-- Las tres restricciones locales implican la exclusión de 4, 6 u 8 fijos.
El grado mínimo uno se pide sólo en el grafo inducido por los fijos. -/
theorem cierre (ht : ¬ D.HasTT) (lo : 4 ≤ F.card) (hi : F.card ≤ 8)
    (minimo : ∀ x ∈ F, 1 ≤ D.degIn F x)
    (salto : ∀ x ∈ F, 0 < (D.nonIn F x).card → 5 ≤ (D.nonIn F x).card)
    (seis : ∀ x ∈ F, (D.nonIn F x).card = 6 → ¬ Pequeno D (D.nonIn F x))
    (cinco : ∀ x ∈ F, (D.nonIn F x).card = 5 → Pequeno D (D.nonIn F x) →
       TrianguloYHoja D (D.nonIn F x)) : False := by
  have cuenta {x : V} (hx : x ∈ F) :
      F.card = 1 + D.degIn F x + (D.nonIn F x).card := by
    rw [D.degIn_eq, D.card_eq_of_mem hx]
    omega
  have top {x y : V} (hx : x ∈ F) (hy : y ∈ D.nonIn F x) : D.degIn F y ≤ 2 := by
    obtain ⟨yf,yx,n⟩ := mem_nonIn.mp hy
    have xx : x ∈ D.nonIn F y := mem_nonIn.mpr
      ⟨hx,Ne.symm yx,fun a => n ((D.adj_comm _ _).mp a)⟩
    have := salto y yf (card_pos.mpr ⟨x,xx⟩)
    have := cuenta yf
    omega
  have small {x : V} (hx : x ∈ F) : Pequeno D (D.nonIn F x) := by
    intro y hy
    refine le_trans (card_le_card ?_) (top hx hy)
    intro z hz
    obtain ⟨h,ad⟩ := mem_nbIn.mp hz
    exact mem_nbIn.mpr ⟨D.nonIn_subset F x h,ad⟩
  have size {x : V} (hx : x ∈ F) (p : 0 < (D.nonIn F x).card) :
      (D.nonIn F x).card = 5 := by
    have := minimo x hx
    have := cuenta hx
    have := salto x hx p
    have ne : (D.nonIn F x).card ≠ 6 := fun h => seis x hx h (small hx)
    omega
  obtain ⟨x,hx,p⟩ := faltaArista D F ht lo
  obtain ⟨T,ts,tc,td⟩ := (cinco x hx (size hx p) (small hx)).1
  have tf := ts.trans (D.nonIn_subset F x)
  have cerrado {t : V} (h : t ∈ T) : D.nbIn T t = D.nbIn F t := by
    refine eq_of_subset_of_card_le ?_ ((top hx (ts h)).trans (td t h).ge)
    intro z hz
    obtain ⟨zt,az⟩ := mem_nbIn.mp hz
    exact mem_nbIn.mpr ⟨tf zt,az⟩
  obtain ⟨t,th⟩ := card_pos.mp (show 0 < T.card by omega)
  have tx := mem_nonIn.mp (ts th)
  have xt : x ∈ D.nonIn F t := mem_nonIn.mpr
    ⟨hx,Ne.symm tx.2.1,fun a => tx.2.2 ((D.adj_comm _ _).mp a)⟩
  have st := size (tf th) (card_pos.mpr ⟨x,xt⟩)
  have dt : D.degIn F t = 2 := by unfold degIn; rw [← cerrado th]; exact td t th
  have total := cuenta (tf th)
  have comp : F \ T = D.nonIn F t := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_sdiff_of_subset tf]; omega)
    intro z hz
    obtain ⟨zf,nt⟩ := mem_sdiff.mp hz
    refine mem_nonIn.mpr ⟨zf,fun e => nt (e.symm ▸ th),fun ad => nt ?_⟩
    have zm : z ∈ D.nbIn F t := mem_nbIn.mpr ⟨zf,ad⟩
    rw [← cerrado th] at zm
    exact (mem_nbIn.mp zm).1
  obtain ⟨y,hy,dy⟩ := (cinco t (tf th) st (small (tf th))).2
  obtain ⟨yf,yn,na⟩ := mem_nonIn.mp hy
  have ny := (mem_sdiff.mp (comp.symm ▸ hy : y ∈ F \ T)).2
  have sy := size yf (card_pos.mpr ⟨t,mem_nonIn.mpr
    ⟨tf th,Ne.symm yn,fun a => na ((D.adj_comm _ _).mp a)⟩⟩)
  have le : D.degIn F y ≤ D.degIn (D.nonIn F t) y := by
    apply card_le_card
    intro z hz
    obtain ⟨zf,ad⟩ := mem_nbIn.mp hz
    refine mem_nbIn.mpr ⟨?_,ad⟩
    rw [← comp]
    refine mem_sdiff.mpr ⟨zf,fun h => ny ?_⟩
    have mem : y ∈ D.nbIn F z := mem_nbIn.mpr ⟨yf,(D.adj_comm _ _).mp ad⟩
    rw [← cerrado h] at mem
    exact (mem_nbIn.mp mem).1
  have := cuenta yf
  omega

#print axioms cierre
end Erdos112.Fijos
