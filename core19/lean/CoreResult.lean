import Blocks58

/-! The seven local exclusions and two non-extension claims below are external
finite obligations. They are arguments of theorems, never added as axioms. -/
namespace K63.Puro.Red31.Core19
open Finset OGraph Piso
open scoped Classical
set_option maxHeartbeats 3200000
abbrev Vertex := Fin 30
abbrev Graph := OGraph Vertex

structure Local (D : Graph) (C : Finset Vertex) (e : ℕ) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn C 5
  hu : C.card = 19
  he : D.arcsIn C = e

structure Seven : Prop where
  p5 : ∀ (D : Graph) C, Local D C 57 → ∀ u ∈ C, D.degIn C u ≠ 5
  p6 : ∀ (D : Graph) C, Local D C 57 → (∀ u ∈ C, D.degIn C u = 6) →
    ∀ u ∈ C, D.arcsIn (D.nonIn C u) ≠ 26
  p7 : ∀ (D : Graph) C, Local D C 57 → (∀ u ∈ C, D.degIn C u = 6) →
    (∀ u ∈ C, D.arcsIn (D.nonIn C u) = 27) → Copy D C R
  p42 : ∀ (D : Graph) C, Local D C 58 → ∀ u ∈ C, ¬ parLados D C u 2 2
  p53 : ∀ (D : Graph) C, Local D C 58 → (∀ u ∈ C, 5 ≤ D.degIn C u) →
    ∀ u ∈ C, ¬ parLados D C u 3 2
  p84 : ∀ (D : Graph) C, Local D C 58 → (∀ u ∈ C, 6 ≤ D.degIn C u) →
    ∀ u ∈ C, ¬ parLados D C u 4 4
  p74 : ∀ (D : Graph) C, Local D C 58 → (∀ u ∈ C, 6 ≤ D.degIn C u) →
    (∀ u ∈ C, D.degIn C u ≤ 7) → ∀ u ∈ C, parLados D C u 4 3 →
    ∃ G : Graph, (G = D ∨ G = Puro.Check20.flip D) ∧
      ∃ k : Fin 5, k ≠ 0 ∧ Copy G C (raw k)

structure Two : Prop where
  e10 : ∀ D : Graph, ¬ D.HasTT → D.NoIndepIn univ 6 → ∀ v, D.degIn univ v = 10 →
    ¬ Copy D (D.nonIn univ v) R
  e74 : ∀ D : Graph, ¬ D.HasTT → D.NoIndepIn univ 6 → ∀ v, D.degIn univ v = 10 →
    ¬ Copy D (D.nonIn univ v) (raw 0)

theorem model57 (s : Seven) (D : Graph) (C : Finset Vertex) (h : Local D C 57) :
    Copy D C R := by
  rcases casos D C h.ht h.hn h.hu h.he with ⟨u,hu,du⟩ | ⟨reg,a⟩
  · exact (s.p5 D C h u hu du).elim
  rcases a with ⟨u,hu,eu⟩ | z
  · exact (s.p6 D C h reg u hu eu).elim
  exact s.p7 D C h reg z

theorem model58 (s : Seven) (D : Graph) (C : Finset Vertex) (h : Local D C 58) :
    Copy D C X := by
  have := h.he
  rcases cuatroCasos D C h.ht h.hn h.hu (by omega) (by omega) with
    ⟨u,hu,pa⟩ | ⟨mi,u,hu,pa⟩ | ⟨mi,b⟩
  · exact (s.p42 D C h u hu pa).elim
  · exact (s.p53 D C h mi u hu pa).elim
  rcases b with ⟨u,hu,pa⟩ | ⟨ma,u,hu,pa⟩
  · exact (s.p84 D C h mi u hu pa).elim
  obtain ⟨G,eq,k,_,cp⟩ := s.p74 D C h mi ma u hu pa
  have x := (block58 G k).mp cp
  rcases eq with rfl | rfl
  · exact x
  exact flipCopy D turnX x

theorem models (s : Seven) (D : Graph) (C : Finset Vertex) (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn C 5) (hc : C.card = 19) (le : D.arcsIn C ≤ 58) :
    Copy D C R ∨ Copy D C X := by
  have := densidad19 D C ht hn hc
  by_cases e : D.arcsIn C = 57
  · exact Or.inl (model57 s D C ⟨ht,hn,hc,e⟩)
  exact Or.inr (model58 s D C ⟨ht,hn,hc,by omega⟩)

theorem core59 (s : Seven) (t : Two) (D : Graph) (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn univ 6) (v : Vertex) (d : D.degIn univ v = 10) :
    59 ≤ D.arcsIn (D.nonIn univ v) := by
  have c : (D.nonIn univ v).card = 19 := by
    have := unionDegree D univ (mem_univ v)
    have : (univ : Finset Vertex).card = 30 := by simp [Vertex]
    omega
  by_contra! h
  rcases models s D _ ht (hn.nonIn (mem_univ v)) c (by omega) with cp | cp
  · exact t.e10 D ht hn v d cp
  exact t.e74 D ht hn v d ((block58 D 0).mpr cp)
end K63.Puro.Red31.Core19
#print axioms K63.Puro.Red31.Core19.core59
#check K63.Puro.Red31.Core19.Seven
#check K63.Puro.Red31.Core19.core59
