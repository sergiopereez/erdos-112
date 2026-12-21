import Extra20

namespace K63.Puro.Check20
open Finset OGraph
open scoped Classical
variable {V : Type} {D : OGraph V} {X : Finset V} {f : ℕ → V}

structure Mark (D : OGraph V) (X : Finset V) (f : ℕ → V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn X 4
  xy : ∀ i < 13, f i ∈ X
  inj : ∀ i < 13, ∀ j < 13, f i = f j → i = j

noncomputable def x (D : OGraph V) (f : ℕ → V) (i j : ℕ) : ℕ :=
  if D.arc (f i) (f j) then 1 else 0

theorem one {i j : ℕ} (a : D.arc (f i) (f j)) : x D f i j = 1 := by unfold x; simp [a]
theorem zero {i j : ℕ} (a : ¬ D.arc (f i) (f j)) : x D f i j = 0 := by unfold x; simp [a]

namespace Mark
variable (P : Mark D X f)
include P

theorem limit (L : List (ℕ × ℕ)) (n : L.IsChain (fun p q => 16*p.1+p.2 < 16*q.1+q.2))
    (r : ∀ p ∈ L, p.1 < 13 ∧ p.2 < 13) :
    (L.map (fun p => x D f p.1 p.2)).sum ≤ D.arcsIn X := by
  let R (p q : ℕ × ℕ) := 16*p.1+p.2 < 16*q.1+q.2
  have : Trans R R R := ⟨fun h k => Nat.lt_trans h k⟩
  have nd : L.Nodup := (show L.IsChain R from n).pairwise.imp
    (by intro a b h e; subst b; exact (Nat.lt_irrefl _) h)
  let g (p : ℕ × ℕ) := (f p.1, f p.2)
  have incl : L.toFinset.image g ⊆ X ×ˢ X := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨a,b⟩ := r p (List.mem_toFinset.mp hp)
    exact mem_product.mpr ⟨P.xy _ a,P.xy _ b⟩
  have inj : Set.InjOn g L.toFinset := by
    intro p hp q hq h
    obtain ⟨a,b⟩ := r p (List.mem_toFinset.mp hp)
    obtain ⟨c,d⟩ := r q (List.mem_toFinset.mp hq)
    exact Prod.ext (P.inj _ a _ c (congrArg Prod.fst h)) (P.inj _ b _ d (congrArg Prod.snd h))
  have sub := card_le_card (filter_subset_filter (fun p => D.arc p.1 p.2) incl)
  change _ ≤ D.arcsIn X at sub
  rw [card_filter,sum_image inj] at sub
  rw [← List.sum_toFinset _ nd]
  exact sub

theorem quad (i j k l : ℕ) (h : i < j ∧ j < k ∧ k < l ∧ l < 13) :
    1 ≤ x D f i j + x D f j i + x D f i k + x D f k i +
      x D f i l + x D f l i + x D f j k + x D f k j +
      x D f j l + x D f l j + x D f k l + x D f l k := by
  have ne {i j : ℕ} (a : i < j) (b : j < 13) : f i ≠ f j :=
    fun e => (Nat.ne_of_lt a) (P.inj i (by omega) j b e)
  have indep {a b : ℕ} (z : x D f a b = 0) : ¬ D.arc (f a) (f b) := by
    intro t
    rw [one t] at z
    omega
  by_contra! h0
  apply P.hn {f i,f j,f k,f l}
  · exact insert_subset (P.xy i (by omega)) (insert_subset (P.xy j (by omega))
      (insert_subset (P.xy k (by omega)) (singleton_subset_iff.mpr (P.xy l h.2.2.2))))
  · rw [card_insert_of_notMem,card_insert_of_notMem,card_pair (ne h.2.2.1 h.2.2.2)]
    · simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ne (by omega) (by omega),ne (by omega) (by omega)⟩
    · simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ne (by omega) (by omega),ne (by omega) (by omega),ne (by omega) (by omega)⟩
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
    first | exact D.irrefl _ | exact indep (by omega)

theorem tri (i j k : ℕ) :
    x D f i j + x D f j k + x D f i k ≤ 2 := by
  unfold x
  split_ifs with a b c
  · exact (P.ht ⟨_,_,_,a,b,c⟩).elim
  all_goals decide

end Mark

set_option maxHeartbeats 900000 in
theorem row0 (P : Mark D X f)
    (a0_1 : D.arc (f 0) (f 1))
    (a0_7 : D.arc (f 0) (f 7))
    (a0_10 : D.arc (f 0) (f 10))
    (a1_2 : D.arc (f 1) (f 2))
    (a1_8 : D.arc (f 1) (f 8))
    (a1_11 : D.arc (f 1) (f 11))
    (a2_0 : D.arc (f 2) (f 0))
    (a2_4 : D.arc (f 2) (f 4))
    (a2_9 : D.arc (f 2) (f 9))
    (a3_4 : D.arc (f 3) (f 4))
    (a3_5 : D.arc (f 3) (f 5))
    (a4_1 : D.arc (f 4) (f 1))
    (a5_0 : D.arc (f 5) (f 0))
    (a6_7 : D.arc (f 6) (f 7))
    (a6_8 : D.arc (f 6) (f 8))
    (a7_2 : D.arc (f 7) (f 2))
    (a9_1 : D.arc (f 9) (f 1))
    (a9_12 : D.arc (f 9) (f 12))
    (a10_11 : D.arc (f 10) (f 11))
    (a10_12 : D.arc (f 10) (f 12))
    (a11_0 : D.arc (f 11) (f 0))
    (a12_2 : D.arc (f 12) (f 2))
    (n0_3 : ¬ D.Adj (f 0) (f 3))
    (n0_4 : ¬ D.Adj (f 0) (f 4))
    (n0_6 : ¬ D.Adj (f 0) (f 6))
    (n0_8 : ¬ D.Adj (f 0) (f 8))
    (n0_9 : ¬ D.Adj (f 0) (f 9))
    (n0_12 : ¬ D.Adj (f 0) (f 12))
    (n1_3 : ¬ D.Adj (f 1) (f 3))
    (n1_5 : ¬ D.Adj (f 1) (f 5))
    (n1_7 : ¬ D.Adj (f 1) (f 7))
    (n1_10 : ¬ D.Adj (f 1) (f 10))
    (n1_12 : ¬ D.Adj (f 1) (f 12))
    (n2_3 : ¬ D.Adj (f 2) (f 3))
    (n2_5 : ¬ D.Adj (f 2) (f 5))
    (n2_6 : ¬ D.Adj (f 2) (f 6))
    (n2_8 : ¬ D.Adj (f 2) (f 8))
    (n2_11 : ¬ D.Adj (f 2) (f 11))
    (n4_5 : ¬ D.Adj (f 4) (f 5))
    (n7_8 : ¬ D.Adj (f 7) (f 8))
    (n9_10 : ¬ D.Adj (f 9) (f 10))
    (n11_12 : ¬ D.Adj (f 11) (f 12))
    (v11_9 : ¬ D.arc (f 11) (f 9))
    : 34 ≤ D.arcsIn X := by
  have z0_3 : x D f 0 3 = 0 := zero (fun t => n0_3 (Or.inl t))
  have z0_4 : x D f 0 4 = 0 := zero (fun t => n0_4 (Or.inl t))
  have z0_6 : x D f 0 6 = 0 := zero (fun t => n0_6 (Or.inl t))
  have z0_8 : x D f 0 8 = 0 := zero (fun t => n0_8 (Or.inl t))
  have z0_9 : x D f 0 9 = 0 := zero (fun t => n0_9 (Or.inl t))
  have z0_12 : x D f 0 12 = 0 := zero (fun t => n0_12 (Or.inl t))
  have z1_3 : x D f 1 3 = 0 := zero (fun t => n1_3 (Or.inl t))
  have z1_5 : x D f 1 5 = 0 := zero (fun t => n1_5 (Or.inl t))
  have z1_7 : x D f 1 7 = 0 := zero (fun t => n1_7 (Or.inl t))
  have z1_10 : x D f 1 10 = 0 := zero (fun t => n1_10 (Or.inl t))
  have z1_12 : x D f 1 12 = 0 := zero (fun t => n1_12 (Or.inl t))
  have z2_3 : x D f 2 3 = 0 := zero (fun t => n2_3 (Or.inl t))
  have z2_5 : x D f 2 5 = 0 := zero (fun t => n2_5 (Or.inl t))
  have z2_6 : x D f 2 6 = 0 := zero (fun t => n2_6 (Or.inl t))
  have z2_8 : x D f 2 8 = 0 := zero (fun t => n2_8 (Or.inl t))
  have z2_11 : x D f 2 11 = 0 := zero (fun t => n2_11 (Or.inl t))
  have z3_0 : x D f 3 0 = 0 := zero (fun t => n0_3 (Or.inr t))
  have z3_1 : x D f 3 1 = 0 := zero (fun t => n1_3 (Or.inr t))
  have z3_2 : x D f 3 2 = 0 := zero (fun t => n2_3 (Or.inr t))
  have z4_0 : x D f 4 0 = 0 := zero (fun t => n0_4 (Or.inr t))
  have z4_5 : x D f 4 5 = 0 := zero (fun t => n4_5 (Or.inl t))
  have z4_8 : x D f 4 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_1,a1_8,t⟩)
  have z4_9 : x D f 4 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_4,t,a2_9⟩)
  have z4_11 : x D f 4 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_1,a1_11,t⟩)
  have z5_1 : x D f 5 1 = 0 := zero (fun t => n1_5 (Or.inr t))
  have z5_2 : x D f 5 2 = 0 := zero (fun t => n2_5 (Or.inr t))
  have z5_4 : x D f 5 4 = 0 := zero (fun t => n4_5 (Or.inr t))
  have z5_7 : x D f 5 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a5_0,a0_7,t⟩)
  have z5_10 : x D f 5 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a5_0,a0_10,t⟩)
  have z5_11 : x D f 5 11 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a11_0,a5_0⟩)
  have z6_0 : x D f 6 0 = 0 := zero (fun t => n0_6 (Or.inr t))
  have z6_2 : x D f 6 2 = 0 := zero (fun t => n2_6 (Or.inr t))
  have z7_1 : x D f 7 1 = 0 := zero (fun t => n1_7 (Or.inr t))
  have z7_4 : x D f 7 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_2,a2_4,t⟩)
  have z7_8 : x D f 7 8 = 0 := zero (fun t => n7_8 (Or.inl t))
  have z7_9 : x D f 7 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_2,a2_9,t⟩)
  have z7_10 : x D f 7 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_7,t,a0_10⟩)
  have z7_12 : x D f 7 12 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a12_2,a7_2⟩)
  have z8_0 : x D f 8 0 = 0 := zero (fun t => n0_8 (Or.inr t))
  have z8_2 : x D f 8 2 = 0 := zero (fun t => n2_8 (Or.inr t))
  have z8_7 : x D f 8 7 = 0 := zero (fun t => n7_8 (Or.inr t))
  have z8_11 : x D f 8 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_8,t,a1_11⟩)
  have z9_0 : x D f 9 0 = 0 := zero (fun t => n0_9 (Or.inr t))
  have z9_4 : x D f 9 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_9,t,a2_4⟩)
  have z9_8 : x D f 9 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_8,t⟩)
  have z9_10 : x D f 9 10 = 0 := zero (fun t => n9_10 (Or.inl t))
  have z9_11 : x D f 9 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_11,t⟩)
  have z10_1 : x D f 10 1 = 0 := zero (fun t => n1_10 (Or.inr t))
  have z10_7 : x D f 10 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_10,t,a0_7⟩)
  have z10_9 : x D f 10 9 = 0 := zero (fun t => n9_10 (Or.inr t))
  have z11_2 : x D f 11 2 = 0 := zero (fun t => n2_11 (Or.inr t))
  have z11_5 : x D f 11 5 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a5_0,a11_0⟩)
  have z11_7 : x D f 11 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a11_0,a0_7,t⟩)
  have z11_8 : x D f 11 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_11,t,a1_8⟩)
  have z11_9 : x D f 11 9 = 0 := zero (v11_9)
  have z11_12 : x D f 11 12 = 0 := zero (fun t => n11_12 (Or.inl t))
  have z12_0 : x D f 12 0 = 0 := zero (fun t => n0_12 (Or.inr t))
  have z12_1 : x D f 12 1 = 0 := zero (fun t => n1_12 (Or.inr t))
  have z12_4 : x D f 12 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a12_2,a2_4,t⟩)
  have z12_7 : x D f 12 7 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a7_2,a12_2⟩)
  have z12_11 : x D f 12 11 = 0 := zero (fun t => n11_12 (Or.inr t))
  have h0 := P.tri 3 7 5 
  simp only [one a3_5] at h0
  have h1 := P.tri 7 3 5 
  simp only [one a3_5] at h1
  have h2 := P.quad 0 3 6 9 (by decide)
  simp only [z0_3,z0_6,z0_9,z3_0,z6_0,z9_0] at h2
  have h3 := P.quad 0 4 6 12 (by decide)
  simp only [z0_4,z0_6,z0_12,z4_0,z6_0,z12_0,z12_4] at h3
  have h4 := P.quad 0 4 8 9 (by decide)
  simp only [z0_4,z0_8,z0_9,z4_0,z4_8,z4_9,z8_0,z9_0,z9_4,z9_8] at h4
  have h5 := P.quad 1 3 7 10 (by decide)
  simp only [z1_3,z1_7,z1_10,z3_1,z7_1,z7_10,z10_1,z10_7] at h5
  have h6 := P.quad 1 3 7 12 (by decide)
  simp only [z1_3,z1_7,z1_12,z3_1,z7_1,z7_12,z12_1,z12_7] at h6
  have h7 := P.quad 1 5 7 10 (by decide)
  simp only [z1_5,z1_7,z1_10,z5_1,z5_7,z5_10,z7_1,z7_10,z10_1,z10_7] at h7
  have h8 := P.quad 1 5 7 12 (by decide)
  simp only [z1_5,z1_7,z1_12,z5_1,z5_7,z7_1,z7_12,z12_1,z12_7] at h8
  have h9 := P.quad 2 3 8 11 (by decide)
  simp only [z2_3,z2_8,z2_11,z3_2,z8_2,z8_11,z11_2,z11_8] at h9
  have h10 := P.quad 2 5 6 11 (by decide)
  simp only [z2_5,z2_6,z2_11,z5_2,z5_11,z6_2,z11_2,z11_5] at h10
  have h11 := P.quad 2 5 8 11 (by decide)
  simp only [z2_5,z2_8,z2_11,z5_2,z5_11,z8_2,z8_11,z11_2,z11_5,z11_8] at h11
  have h12 := P.quad 3 6 9 10 (by decide)
  simp only [z9_10,z10_9] at h12
  have h13 := P.quad 4 5 9 11 (by decide)
  simp only [z4_5,z4_9,z4_11,z5_4,z5_11,z9_4,z9_11,z11_5,z11_9] at h13
  have h14 := P.quad 4 7 8 10 (by decide)
  simp only [z4_8,z7_4,z7_8,z7_10,z8_7,z10_7] at h14
  have h15 := P.quad 4 7 9 10 (by decide)
  simp only [z4_9,z7_4,z7_9,z7_10,z9_4,z9_10,z10_7,z10_9] at h15
  have h16 := P.quad 7 8 9 10 (by decide)
  simp only [z7_8,z7_9,z7_10,z8_7,z9_8,z9_10,z10_7,z10_9] at h16
  have h17 := P.quad 7 8 11 12 (by decide)
  simp only [z7_8,z7_12,z8_7,z8_11,z11_7,z11_8,z11_12,z12_7,z12_11] at h17
  have pos := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 (Nat.add_le_add h3 h3)) (Nat.add_le_add h4 (Nat.add_le_add h5 h6))) (Nat.add_le_add (Nat.add_le_add h6 (Nat.add_le_add h7 h7)) (Nat.add_le_add h8 (Nat.add_le_add h8 h9)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h9 (Nat.add_le_add h10 h10)) (Nat.add_le_add h11 (Nat.add_le_add h11 h12))) (Nat.add_le_add (Nat.add_le_add h13 (Nat.add_le_add h13 h14)) (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h17 h17)))))
  have neg := (Nat.add_le_add h0 h1)
  have lim := P.limit [(0,1),(0,7),(0,10),(1,2),(1,8),(1,11),(2,0),(2,4),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,1),(4,6),(4,7),(4,10),(4,12),(5,0),(5,6),(5,8),(5,9),(5,12),(6,3),(6,4),(6,5),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,2),(7,3),(7,5),(7,11),(8,3),(8,4),(8,5),(8,9),(8,10),(8,12),(9,1),(9,3),(9,5),(9,6),(9,7),(9,12),(10,3),(10,4),(10,5),(10,6),(10,8),(10,11),(10,12),(11,0),(11,3),(11,4),(11,6),(12,2),(12,3),(12,5),(12,6),(12,8)] (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one a0_1,one a0_7,one a0_10,one a1_2,one a1_8,one a1_11,one a2_0,one a2_4,one a2_9,one a3_4,one a3_5,one a4_1,one a5_0,one a6_7,one a6_8,one a7_2,one a9_1,one a9_12,one a10_11,one a10_12,one a11_0,one a12_2] at lim
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  by_contra! hsmall
  omega

set_option maxHeartbeats 900000 in
theorem row1 (P : Mark D X f)
    (a0_1 : D.arc (f 0) (f 1))
    (a0_4 : D.arc (f 0) (f 4))
    (a0_10 : D.arc (f 0) (f 10))
    (a1_2 : D.arc (f 1) (f 2))
    (a1_7 : D.arc (f 1) (f 7))
    (a1_11 : D.arc (f 1) (f 11))
    (a2_0 : D.arc (f 2) (f 0))
    (a2_8 : D.arc (f 2) (f 8))
    (a2_9 : D.arc (f 2) (f 9))
    (a3_4 : D.arc (f 3) (f 4))
    (a3_5 : D.arc (f 3) (f 5))
    (a4_2 : D.arc (f 4) (f 2))
    (a5_1 : D.arc (f 5) (f 1))
    (a6_7 : D.arc (f 6) (f 7))
    (a6_8 : D.arc (f 6) (f 8))
    (a7_0 : D.arc (f 7) (f 0))
    (a9_1 : D.arc (f 9) (f 1))
    (a9_12 : D.arc (f 9) (f 12))
    (a10_11 : D.arc (f 10) (f 11))
    (a10_12 : D.arc (f 10) (f 12))
    (a11_0 : D.arc (f 11) (f 0))
    (a12_2 : D.arc (f 12) (f 2))
    (n0_3 : ¬ D.Adj (f 0) (f 3))
    (n0_5 : ¬ D.Adj (f 0) (f 5))
    (n0_6 : ¬ D.Adj (f 0) (f 6))
    (n0_8 : ¬ D.Adj (f 0) (f 8))
    (n0_9 : ¬ D.Adj (f 0) (f 9))
    (n0_12 : ¬ D.Adj (f 0) (f 12))
    (n1_3 : ¬ D.Adj (f 1) (f 3))
    (n1_4 : ¬ D.Adj (f 1) (f 4))
    (n1_6 : ¬ D.Adj (f 1) (f 6))
    (n1_8 : ¬ D.Adj (f 1) (f 8))
    (n1_10 : ¬ D.Adj (f 1) (f 10))
    (n1_12 : ¬ D.Adj (f 1) (f 12))
    (n2_3 : ¬ D.Adj (f 2) (f 3))
    (n2_5 : ¬ D.Adj (f 2) (f 5))
    (n2_6 : ¬ D.Adj (f 2) (f 6))
    (n2_7 : ¬ D.Adj (f 2) (f 7))
    (n2_10 : ¬ D.Adj (f 2) (f 10))
    (n2_11 : ¬ D.Adj (f 2) (f 11))
    (n4_5 : ¬ D.Adj (f 4) (f 5))
    (n7_8 : ¬ D.Adj (f 7) (f 8))
    (n9_10 : ¬ D.Adj (f 9) (f 10))
    (n11_12 : ¬ D.Adj (f 11) (f 12))
    (v11_9 : ¬ D.arc (f 11) (f 9))
    : 34 ≤ D.arcsIn X := by
  have z0_3 : x D f 0 3 = 0 := zero (fun t => n0_3 (Or.inl t))
  have z0_5 : x D f 0 5 = 0 := zero (fun t => n0_5 (Or.inl t))
  have z0_6 : x D f 0 6 = 0 := zero (fun t => n0_6 (Or.inl t))
  have z0_8 : x D f 0 8 = 0 := zero (fun t => n0_8 (Or.inl t))
  have z0_9 : x D f 0 9 = 0 := zero (fun t => n0_9 (Or.inl t))
  have z0_12 : x D f 0 12 = 0 := zero (fun t => n0_12 (Or.inl t))
  have z1_3 : x D f 1 3 = 0 := zero (fun t => n1_3 (Or.inl t))
  have z1_4 : x D f 1 4 = 0 := zero (fun t => n1_4 (Or.inl t))
  have z1_6 : x D f 1 6 = 0 := zero (fun t => n1_6 (Or.inl t))
  have z1_8 : x D f 1 8 = 0 := zero (fun t => n1_8 (Or.inl t))
  have z1_10 : x D f 1 10 = 0 := zero (fun t => n1_10 (Or.inl t))
  have z1_12 : x D f 1 12 = 0 := zero (fun t => n1_12 (Or.inl t))
  have z2_3 : x D f 2 3 = 0 := zero (fun t => n2_3 (Or.inl t))
  have z2_5 : x D f 2 5 = 0 := zero (fun t => n2_5 (Or.inl t))
  have z2_6 : x D f 2 6 = 0 := zero (fun t => n2_6 (Or.inl t))
  have z2_7 : x D f 2 7 = 0 := zero (fun t => n2_7 (Or.inl t))
  have z2_10 : x D f 2 10 = 0 := zero (fun t => n2_10 (Or.inl t))
  have z2_11 : x D f 2 11 = 0 := zero (fun t => n2_11 (Or.inl t))
  have z3_0 : x D f 3 0 = 0 := zero (fun t => n0_3 (Or.inr t))
  have z3_1 : x D f 3 1 = 0 := zero (fun t => n1_3 (Or.inr t))
  have z3_2 : x D f 3 2 = 0 := zero (fun t => n2_3 (Or.inr t))
  have z4_1 : x D f 4 1 = 0 := zero (fun t => n1_4 (Or.inr t))
  have z4_5 : x D f 4 5 = 0 := zero (fun t => n4_5 (Or.inl t))
  have z4_8 : x D f 4 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_2,a2_8,t⟩)
  have z4_9 : x D f 4 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_2,a2_9,t⟩)
  have z4_10 : x D f 4 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_4,t,a0_10⟩)
  have z4_12 : x D f 4 12 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a12_2,a4_2⟩)
  have z5_0 : x D f 5 0 = 0 := zero (fun t => n0_5 (Or.inr t))
  have z5_2 : x D f 5 2 = 0 := zero (fun t => n2_5 (Or.inr t))
  have z5_4 : x D f 5 4 = 0 := zero (fun t => n4_5 (Or.inr t))
  have z5_7 : x D f 5 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a5_1,a1_7,t⟩)
  have z5_9 : x D f 5 9 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a9_1,a5_1⟩)
  have z5_11 : x D f 5 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a5_1,a1_11,t⟩)
  have z6_0 : x D f 6 0 = 0 := zero (fun t => n0_6 (Or.inr t))
  have z6_1 : x D f 6 1 = 0 := zero (fun t => n1_6 (Or.inr t))
  have z6_2 : x D f 6 2 = 0 := zero (fun t => n2_6 (Or.inr t))
  have z7_2 : x D f 7 2 = 0 := zero (fun t => n2_7 (Or.inr t))
  have z7_4 : x D f 7 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_0,a0_4,t⟩)
  have z7_8 : x D f 7 8 = 0 := zero (fun t => n7_8 (Or.inl t))
  have z7_10 : x D f 7 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_0,a0_10,t⟩)
  have z7_11 : x D f 7 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_7,t,a1_11⟩)
  have z8_0 : x D f 8 0 = 0 := zero (fun t => n0_8 (Or.inr t))
  have z8_1 : x D f 8 1 = 0 := zero (fun t => n1_8 (Or.inr t))
  have z8_7 : x D f 8 7 = 0 := zero (fun t => n7_8 (Or.inr t))
  have z8_9 : x D f 8 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_8,t,a2_9⟩)
  have z9_0 : x D f 9 0 = 0 := zero (fun t => n0_9 (Or.inr t))
  have z9_5 : x D f 9 5 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a5_1,a9_1⟩)
  have z9_7 : x D f 9 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_7,t⟩)
  have z9_8 : x D f 9 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_9,t,a2_8⟩)
  have z9_10 : x D f 9 10 = 0 := zero (fun t => n9_10 (Or.inl t))
  have z9_11 : x D f 9 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_11,t⟩)
  have z10_1 : x D f 10 1 = 0 := zero (fun t => n1_10 (Or.inr t))
  have z10_2 : x D f 10 2 = 0 := zero (fun t => n2_10 (Or.inr t))
  have z10_4 : x D f 10 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_10,t,a0_4⟩)
  have z10_9 : x D f 10 9 = 0 := zero (fun t => n9_10 (Or.inr t))
  have z11_2 : x D f 11 2 = 0 := zero (fun t => n2_11 (Or.inr t))
  have z11_4 : x D f 11 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a11_0,a0_4,t⟩)
  have z11_7 : x D f 11 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_11,t,a1_7⟩)
  have z11_9 : x D f 11 9 = 0 := zero (v11_9)
  have z11_12 : x D f 11 12 = 0 := zero (fun t => n11_12 (Or.inl t))
  have z12_0 : x D f 12 0 = 0 := zero (fun t => n0_12 (Or.inr t))
  have z12_1 : x D f 12 1 = 0 := zero (fun t => n1_12 (Or.inr t))
  have z12_4 : x D f 12 4 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a4_2,a12_2⟩)
  have z12_8 : x D f 12 8 = 0 := zero (fun t => P.ht ⟨_,_,_,a12_2,a2_8,t⟩)
  have z12_11 : x D f 12 11 = 0 := zero (fun t => n11_12 (Or.inr t))
  have h0 := P.tri 3 8 4 
  simp only [one a3_4] at h0
  have h1 := P.tri 8 3 4 
  simp only [one a3_4] at h1
  have h2 := P.quad 0 3 8 9 (by decide)
  simp only [z0_3,z0_8,z0_9,z3_0,z8_0,z8_9,z9_0,z9_8] at h2
  have h3 := P.quad 0 5 6 9 (by decide)
  simp only [z0_5,z0_6,z0_9,z5_0,z5_9,z6_0,z9_0,z9_5] at h3
  have h4 := P.quad 0 5 6 12 (by decide)
  simp only [z0_5,z0_6,z0_12,z5_0,z6_0,z12_0] at h4
  have h5 := P.quad 0 5 8 9 (by decide)
  simp only [z0_5,z0_8,z0_9,z5_0,z5_9,z8_0,z8_9,z9_0,z9_5,z9_8] at h5
  have h6 := P.quad 1 3 6 12 (by decide)
  simp only [z1_3,z1_6,z1_12,z3_1,z6_1,z12_1] at h6
  have h7 := P.quad 1 3 8 12 (by decide)
  simp only [z1_3,z1_8,z1_12,z3_1,z8_1,z12_1,z12_8] at h7
  have h8 := P.quad 1 4 6 10 (by decide)
  simp only [z1_4,z1_6,z1_10,z4_1,z4_10,z6_1,z10_1,z10_4] at h8
  have h9 := P.quad 1 4 8 10 (by decide)
  simp only [z1_4,z1_8,z1_10,z4_1,z4_8,z4_10,z8_1,z10_1,z10_4] at h9
  have h10 := P.quad 1 4 8 12 (by decide)
  simp only [z1_4,z1_8,z1_12,z4_1,z4_8,z4_12,z8_1,z12_1,z12_4,z12_8] at h10
  have h11 := P.quad 2 3 6 11 (by decide)
  simp only [z2_3,z2_6,z2_11,z3_2,z6_2,z11_2] at h11
  have h12 := P.quad 2 3 7 10 (by decide)
  simp only [z2_3,z2_7,z2_10,z3_2,z7_2,z7_10,z10_2] at h12
  have h13 := P.quad 2 5 7 11 (by decide)
  simp only [z2_5,z2_7,z2_11,z5_2,z5_7,z5_11,z7_2,z7_11,z11_2,z11_7] at h13
  have h14 := P.quad 4 5 7 12 (by decide)
  simp only [z4_5,z4_12,z5_4,z5_7,z7_4,z12_4] at h14
  have h15 := P.quad 4 5 9 10 (by decide)
  simp only [z4_5,z4_9,z4_10,z5_4,z5_9,z9_5,z9_10,z10_4,z10_9] at h15
  have h16 := P.quad 4 5 11 12 (by decide)
  simp only [z4_5,z4_12,z5_4,z5_11,z11_4,z11_12,z12_4,z12_11] at h16
  have h17 := P.quad 4 7 11 12 (by decide)
  simp only [z4_12,z7_4,z7_11,z11_4,z11_7,z11_12,z12_4,z12_11] at h17
  have h18 := P.quad 7 8 9 11 (by decide)
  simp only [z7_8,z7_11,z8_7,z8_9,z9_7,z9_8,z9_11,z11_7,z11_9] at h18
  have pos := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h2) (Nat.add_le_add h2 h3)) (Nat.add_le_add (Nat.add_le_add h3 h4) (Nat.add_le_add h5 (Nat.add_le_add h5 h5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h6 h6) (Nat.add_le_add h7 h8)) (Nat.add_le_add (Nat.add_le_add h8 h8) (Nat.add_le_add h9 (Nat.add_le_add h9 h9))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h10 h10) (Nat.add_le_add h11 h12)) (Nat.add_le_add (Nat.add_le_add h12 h12) (Nat.add_le_add h13 (Nat.add_le_add h13 h14)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h15 h15) (Nat.add_le_add h15 h16)) (Nat.add_le_add (Nat.add_le_add h17 h17) (Nat.add_le_add h18 (Nat.add_le_add h18 h18))))))
  have neg := (Nat.add_le_add h0 h1)
  have lim := P.limit [(0,1),(0,4),(0,10),(1,2),(1,7),(1,11),(2,0),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,2),(4,6),(4,7),(4,11),(5,1),(5,6),(5,8),(5,10),(5,12),(6,3),(6,4),(6,5),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,0),(7,3),(7,5),(7,9),(7,12),(8,3),(8,4),(8,5),(8,10),(8,11),(8,12),(9,1),(9,3),(9,4),(9,6),(9,12),(10,3),(10,5),(10,6),(10,7),(10,8),(10,11),(10,12),(11,0),(11,3),(11,5),(11,6),(11,8),(12,2),(12,3),(12,5),(12,6),(12,7)] (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one a0_1,one a0_4,one a0_10,one a1_2,one a1_7,one a1_11,one a2_0,one a2_8,one a2_9,one a3_4,one a3_5,one a4_2,one a5_1,one a6_7,one a6_8,one a7_0,one a9_1,one a9_12,one a10_11,one a10_12,one a11_0,one a12_2] at lim
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  by_contra! hsmall
  omega

set_option maxHeartbeats 900000 in
theorem row2 (P : Mark D X f)
    (a0_1 : D.arc (f 0) (f 1))
    (a0_5 : D.arc (f 0) (f 5))
    (a0_10 : D.arc (f 0) (f 10))
    (a1_2 : D.arc (f 1) (f 2))
    (a1_7 : D.arc (f 1) (f 7))
    (a1_11 : D.arc (f 1) (f 11))
    (a2_0 : D.arc (f 2) (f 0))
    (a2_4 : D.arc (f 2) (f 4))
    (a2_9 : D.arc (f 2) (f 9))
    (a3_4 : D.arc (f 3) (f 4))
    (a3_5 : D.arc (f 3) (f 5))
    (a4_1 : D.arc (f 4) (f 1))
    (a6_7 : D.arc (f 6) (f 7))
    (a6_8 : D.arc (f 6) (f 8))
    (a7_0 : D.arc (f 7) (f 0))
    (a8_2 : D.arc (f 8) (f 2))
    (a9_1 : D.arc (f 9) (f 1))
    (a9_12 : D.arc (f 9) (f 12))
    (a10_11 : D.arc (f 10) (f 11))
    (a10_12 : D.arc (f 10) (f 12))
    (a11_0 : D.arc (f 11) (f 0))
    (a12_2 : D.arc (f 12) (f 2))
    (n0_3 : ¬ D.Adj (f 0) (f 3))
    (n0_4 : ¬ D.Adj (f 0) (f 4))
    (n0_6 : ¬ D.Adj (f 0) (f 6))
    (n0_8 : ¬ D.Adj (f 0) (f 8))
    (n0_9 : ¬ D.Adj (f 0) (f 9))
    (n0_12 : ¬ D.Adj (f 0) (f 12))
    (n1_3 : ¬ D.Adj (f 1) (f 3))
    (n1_5 : ¬ D.Adj (f 1) (f 5))
    (n1_6 : ¬ D.Adj (f 1) (f 6))
    (n1_8 : ¬ D.Adj (f 1) (f 8))
    (n1_10 : ¬ D.Adj (f 1) (f 10))
    (n1_12 : ¬ D.Adj (f 1) (f 12))
    (n2_3 : ¬ D.Adj (f 2) (f 3))
    (n2_5 : ¬ D.Adj (f 2) (f 5))
    (n2_6 : ¬ D.Adj (f 2) (f 6))
    (n2_7 : ¬ D.Adj (f 2) (f 7))
    (n2_10 : ¬ D.Adj (f 2) (f 10))
    (n2_11 : ¬ D.Adj (f 2) (f 11))
    (n4_5 : ¬ D.Adj (f 4) (f 5))
    (n7_8 : ¬ D.Adj (f 7) (f 8))
    (n9_10 : ¬ D.Adj (f 9) (f 10))
    (n11_12 : ¬ D.Adj (f 11) (f 12))
    (v11_9 : ¬ D.arc (f 11) (f 9))
    : 34 ≤ D.arcsIn X := by
  have z0_3 : x D f 0 3 = 0 := zero (fun t => n0_3 (Or.inl t))
  have z0_4 : x D f 0 4 = 0 := zero (fun t => n0_4 (Or.inl t))
  have z0_6 : x D f 0 6 = 0 := zero (fun t => n0_6 (Or.inl t))
  have z0_8 : x D f 0 8 = 0 := zero (fun t => n0_8 (Or.inl t))
  have z0_9 : x D f 0 9 = 0 := zero (fun t => n0_9 (Or.inl t))
  have z0_12 : x D f 0 12 = 0 := zero (fun t => n0_12 (Or.inl t))
  have z1_3 : x D f 1 3 = 0 := zero (fun t => n1_3 (Or.inl t))
  have z1_5 : x D f 1 5 = 0 := zero (fun t => n1_5 (Or.inl t))
  have z1_6 : x D f 1 6 = 0 := zero (fun t => n1_6 (Or.inl t))
  have z1_8 : x D f 1 8 = 0 := zero (fun t => n1_8 (Or.inl t))
  have z1_10 : x D f 1 10 = 0 := zero (fun t => n1_10 (Or.inl t))
  have z1_12 : x D f 1 12 = 0 := zero (fun t => n1_12 (Or.inl t))
  have z2_3 : x D f 2 3 = 0 := zero (fun t => n2_3 (Or.inl t))
  have z2_5 : x D f 2 5 = 0 := zero (fun t => n2_5 (Or.inl t))
  have z2_6 : x D f 2 6 = 0 := zero (fun t => n2_6 (Or.inl t))
  have z2_7 : x D f 2 7 = 0 := zero (fun t => n2_7 (Or.inl t))
  have z2_10 : x D f 2 10 = 0 := zero (fun t => n2_10 (Or.inl t))
  have z2_11 : x D f 2 11 = 0 := zero (fun t => n2_11 (Or.inl t))
  have z3_0 : x D f 3 0 = 0 := zero (fun t => n0_3 (Or.inr t))
  have z3_1 : x D f 3 1 = 0 := zero (fun t => n1_3 (Or.inr t))
  have z3_2 : x D f 3 2 = 0 := zero (fun t => n2_3 (Or.inr t))
  have z4_0 : x D f 4 0 = 0 := zero (fun t => n0_4 (Or.inr t))
  have z4_5 : x D f 4 5 = 0 := zero (fun t => n4_5 (Or.inl t))
  have z4_7 : x D f 4 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_1,a1_7,t⟩)
  have z4_9 : x D f 4 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_4,t,a2_9⟩)
  have z4_11 : x D f 4 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a4_1,a1_11,t⟩)
  have z5_1 : x D f 5 1 = 0 := zero (fun t => n1_5 (Or.inr t))
  have z5_2 : x D f 5 2 = 0 := zero (fun t => n2_5 (Or.inr t))
  have z5_4 : x D f 5 4 = 0 := zero (fun t => n4_5 (Or.inr t))
  have z5_10 : x D f 5 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_5,t,a0_10⟩)
  have z6_0 : x D f 6 0 = 0 := zero (fun t => n0_6 (Or.inr t))
  have z6_1 : x D f 6 1 = 0 := zero (fun t => n1_6 (Or.inr t))
  have z6_2 : x D f 6 2 = 0 := zero (fun t => n2_6 (Or.inr t))
  have z7_2 : x D f 7 2 = 0 := zero (fun t => n2_7 (Or.inr t))
  have z7_5 : x D f 7 5 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_0,a0_5,t⟩)
  have z7_8 : x D f 7 8 = 0 := zero (fun t => n7_8 (Or.inl t))
  have z7_10 : x D f 7 10 = 0 := zero (fun t => P.ht ⟨_,_,_,a7_0,a0_10,t⟩)
  have z7_11 : x D f 7 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_7,t,a1_11⟩)
  have z8_0 : x D f 8 0 = 0 := zero (fun t => n0_8 (Or.inr t))
  have z8_1 : x D f 8 1 = 0 := zero (fun t => n1_8 (Or.inr t))
  have z8_4 : x D f 8 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a8_2,a2_4,t⟩)
  have z8_7 : x D f 8 7 = 0 := zero (fun t => n7_8 (Or.inr t))
  have z8_9 : x D f 8 9 = 0 := zero (fun t => P.ht ⟨_,_,_,a8_2,a2_9,t⟩)
  have z8_12 : x D f 8 12 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a12_2,a8_2⟩)
  have z9_0 : x D f 9 0 = 0 := zero (fun t => n0_9 (Or.inr t))
  have z9_4 : x D f 9 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a2_9,t,a2_4⟩)
  have z9_7 : x D f 9 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_7,t⟩)
  have z9_10 : x D f 9 10 = 0 := zero (fun t => n9_10 (Or.inl t))
  have z9_11 : x D f 9 11 = 0 := zero (fun t => P.ht ⟨_,_,_,a9_1,a1_11,t⟩)
  have z10_1 : x D f 10 1 = 0 := zero (fun t => n1_10 (Or.inr t))
  have z10_2 : x D f 10 2 = 0 := zero (fun t => n2_10 (Or.inr t))
  have z10_5 : x D f 10 5 = 0 := zero (fun t => P.ht ⟨_,_,_,a0_10,t,a0_5⟩)
  have z10_9 : x D f 10 9 = 0 := zero (fun t => n9_10 (Or.inr t))
  have z11_2 : x D f 11 2 = 0 := zero (fun t => n2_11 (Or.inr t))
  have z11_5 : x D f 11 5 = 0 := zero (fun t => P.ht ⟨_,_,_,a11_0,a0_5,t⟩)
  have z11_7 : x D f 11 7 = 0 := zero (fun t => P.ht ⟨_,_,_,a1_11,t,a1_7⟩)
  have z11_9 : x D f 11 9 = 0 := zero (v11_9)
  have z11_12 : x D f 11 12 = 0 := zero (fun t => n11_12 (Or.inl t))
  have z12_0 : x D f 12 0 = 0 := zero (fun t => n0_12 (Or.inr t))
  have z12_1 : x D f 12 1 = 0 := zero (fun t => n1_12 (Or.inr t))
  have z12_4 : x D f 12 4 = 0 := zero (fun t => P.ht ⟨_,_,_,a12_2,a2_4,t⟩)
  have z12_8 : x D f 12 8 = 0 := zero (fun t => P.ht ⟨_,_,_,t,a8_2,a12_2⟩)
  have z12_11 : x D f 12 11 = 0 := zero (fun t => n11_12 (Or.inr t))
  have h0 := P.quad 0 3 8 9 (by decide)
  simp only [z0_3,z0_8,z0_9,z3_0,z8_0,z8_9,z9_0] at h0
  have h1 := P.quad 0 4 6 9 (by decide)
  simp only [z0_4,z0_6,z0_9,z4_0,z4_9,z6_0,z9_0,z9_4] at h1
  have h2 := P.quad 0 4 8 9 (by decide)
  simp only [z0_4,z0_8,z0_9,z4_0,z4_9,z8_0,z8_4,z8_9,z9_0,z9_4] at h2
  have h3 := P.quad 0 4 8 12 (by decide)
  simp only [z0_4,z0_8,z0_12,z4_0,z8_0,z8_4,z8_12,z12_0,z12_4,z12_8] at h3
  have h4 := P.quad 1 3 6 12 (by decide)
  simp only [z1_3,z1_6,z1_12,z3_1,z6_1,z12_1] at h4
  have h5 := P.quad 1 3 8 12 (by decide)
  simp only [z1_3,z1_8,z1_12,z3_1,z8_1,z8_12,z12_1,z12_8] at h5
  have h6 := P.quad 1 5 6 12 (by decide)
  simp only [z1_5,z1_6,z1_12,z5_1,z6_1,z12_1] at h6
  have h7 := P.quad 1 5 8 10 (by decide)
  simp only [z1_5,z1_8,z1_10,z5_1,z5_10,z8_1,z10_1,z10_5] at h7
  have h8 := P.quad 1 5 8 12 (by decide)
  simp only [z1_5,z1_8,z1_12,z5_1,z8_1,z8_12,z12_1,z12_8] at h8
  have h9 := P.quad 2 3 6 10 (by decide)
  simp only [z2_3,z2_6,z2_10,z3_2,z6_2,z10_2] at h9
  have h10 := P.quad 2 3 6 11 (by decide)
  simp only [z2_3,z2_6,z2_11,z3_2,z6_2,z11_2] at h10
  have h11 := P.quad 2 3 7 10 (by decide)
  simp only [z2_3,z2_7,z2_10,z3_2,z7_2,z7_10,z10_2] at h11
  have h12 := P.quad 2 3 7 11 (by decide)
  simp only [z2_3,z2_7,z2_11,z3_2,z7_2,z7_11,z11_2,z11_7] at h12
  have h13 := P.quad 2 5 6 10 (by decide)
  simp only [z2_5,z2_6,z2_10,z5_2,z5_10,z6_2,z10_2,z10_5] at h13
  have h14 := P.quad 2 5 7 10 (by decide)
  simp only [z2_5,z2_7,z2_10,z5_2,z5_10,z7_2,z7_5,z7_10,z10_2,z10_5] at h14
  have h15 := P.quad 2 5 7 11 (by decide)
  simp only [z2_5,z2_7,z2_11,z5_2,z7_2,z7_5,z7_11,z11_2,z11_5,z11_7] at h15
  have h16 := P.quad 4 5 9 10 (by decide)
  simp only [z4_5,z4_9,z5_4,z5_10,z9_4,z9_10,z10_5,z10_9] at h16
  have h17 := P.quad 4 5 11 12 (by decide)
  simp only [z4_5,z4_11,z5_4,z11_5,z11_12,z12_4,z12_11] at h17
  have h18 := P.quad 4 7 9 11 (by decide)
  simp only [z4_7,z4_9,z4_11,z7_11,z9_4,z9_7,z9_11,z11_7,z11_9] at h18
  have h19 := P.quad 7 8 9 10 (by decide)
  simp only [z7_8,z7_10,z8_7,z8_9,z9_7,z9_10,z10_9] at h19
  have h20 := P.quad 7 8 11 12 (by decide)
  simp only [z7_8,z7_11,z8_7,z8_12,z11_7,z11_12,z12_8,z12_11] at h20
  have pos := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h1 h1)) (Nat.add_le_add (Nat.add_le_add h2 h3) (Nat.add_le_add h3 h4))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h5 h5) (Nat.add_le_add h6 h7)) (Nat.add_le_add (Nat.add_le_add h7 h8) (Nat.add_le_add h9 (Nat.add_le_add h10 h11))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h12 h12) (Nat.add_le_add h13 h13)) (Nat.add_le_add (Nat.add_le_add h14 h15) (Nat.add_le_add h15 h16))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h16 h16) (Nat.add_le_add h17 h18)) (Nat.add_le_add (Nat.add_le_add h18 h19) (Nat.add_le_add h20 (Nat.add_le_add h20 h20))))))
  have lim := P.limit [(0,1),(0,5),(0,10),(1,2),(1,7),(1,11),(2,0),(2,4),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,1),(4,6),(4,8),(4,10),(4,12),(5,6),(5,7),(5,8),(5,9),(5,11),(5,12),(6,3),(6,4),(6,5),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,0),(7,3),(7,4),(7,9),(7,12),(8,2),(8,3),(8,5),(8,10),(8,11),(9,1),(9,3),(9,5),(9,6),(9,8),(9,12),(10,3),(10,4),(10,6),(10,7),(10,8),(10,11),(10,12),(11,0),(11,3),(11,4),(11,6),(11,8),(12,2),(12,3),(12,5),(12,6),(12,7)] (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one a0_1,one a0_5,one a0_10,one a1_2,one a1_7,one a1_11,one a2_0,one a2_4,one a2_9,one a3_4,one a3_5,one a4_1,one a6_7,one a6_8,one a7_0,one a8_2,one a9_1,one a9_12,one a10_11,one a10_12,one a11_0,one a12_2] at lim
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  by_contra! hsmall
  omega

end K63.Puro.Check20
