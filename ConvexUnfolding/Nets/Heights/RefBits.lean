module

public import ConvexUnfolding.Nets.Heights.FixedBits
public import ConvexUnfolding.Nets.Heights.SourceFacets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Quadratic bit bounds for every reference coordinate (`Con.RefBitsBound`)

Module `ConvexUnfolding.Nets.Heights.RefBits`, namespace
`ConvexUnfolding.SectionI.SizeBounds`.

`Con.refPoint o v` is the jet value at `0` of the first facet corner labeled `v` (or `0`). Every facet
of `o.facets` is a source-fan facet or a rotated fixed history facet (`reference_decomposition`,
`splice_mem`, `mem_referenceCells_facet`).
* Source corners: the inherited `SourceCoordinateHeights.macro_source_value_heights` at `u = 0` gives
  binary height `pointExponent 0 G = 192·G + 196`, `G = gradientExponent N T L bits = O((|x|+H)^2)`
  (`gradientExponent_le` of `ConvexUnfolding.Nets.Heights.SourceFacets`).
* Fixed corners: `fixed_corner_heights` of `ConvexUnfolding.Nets.Heights.FixedBits` (`1096` for `x, y`;
  `54·LT + 4·bitLength(N+1) + K·(m+1) + 130000` for heights, `m = 2H+12`).

**Proved:** `ref_bits_bound : ∃ cC dC, Con.RefBitsBound cC dC` (no hypotheses; the constants contain
the non-evaluated input-independent constant `K` of `poly_bound`), and
`size_bounds_quad_of_fixed : Con.FixedPartBound D E → Con.SizeBoundsQuadStatement` for every `D E`
(the fixed-part bound is the only hypothesis of the quadratic `size_bounds`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.CyclicHistory ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.SourceRootedFan ConvexUnfolding.SectionC.SourceCoordinateHeights
open ConvexUnfolding.SectionC.SourceCoefficientHeights ConvexUnfolding.SectionC.SourceFinitePrecision
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength compressionBits reliefExponent)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-- One bound for all three coordinates of one corner. -/
def CornerBits (B : Nat) (e : E3) : Prop :=
  Con.ratBits (totalJet e.x).value≤B ∧ Con.ratBits (totalJet e.y).value≤B ∧ Con.ratBits (totalJet e.z).value≤B

theorem cornerBits_of_height (B : Nat) (e : E3) (hx : Height B (totalJet e.x).value)
    (hy : Height B (totalJet e.y).value) (hz : Height B (totalJet e.z).value) : CornerBits (B+1) e :=
  ⟨ratBits_le_height _ _ hx,ratBits_le_height _ _ hy,ratBits_le_height _ _ hz⟩

theorem cornerBits_mono (B B' : Nat) (e : E3) (h : CornerBits B e) (hB : B≤B') : CornerBits B' e :=
  ⟨Nat.le_trans h.1 hB,Nat.le_trans h.2.1 hB,Nat.le_trans h.2.2 hB⟩

theorem bitLength_succ_le (N : Nat) : bitLength (N+1)≤N+2 := bitLength_le_self (N+1)

theorem fixed_arith (K n Hx xl LT LN N : Nat) (hn : n=xl+Hx) (hN : N≤12*xl) (hLT : LT≤2*N)
    (hLN : LN≤N+2) :
    max 1096 (54*LT+4*LN+K*(2*Hx+12+1)+130000)+1≤(192661056+2*K)*n^2+(2761541+13*K+130009) := by
  have hn2 : n≤n*n := Nat.le_mul_self n
  have e1 : (192661056+2*K)*n^2=192661056*(n*n)+2*K*(n*n) := by rw [Nat.add_mul,Nat.pow_two]
  have hmul : K*(2*Hx+12+1)≤K*(2*n+13) := Nat.mul_le_mul_left K (by omega)
  have heq : K*(2*n+13)=2*K*n+13*K := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm K 2,Nat.mul_comm K 13]
  have hKn : 2*K*n≤2*K*(n*n) := Nat.mul_le_mul_left _ hn2
  have h2 : max 1096 (54*LT+4*LN+K*(2*Hx+12+1)+130000)≤54*LT+4*LN+K*(2*Hx+12+1)+130000+1096 :=
    Nat.max_le.mpr ⟨by omega,by omega⟩
  refine Nat.le_trans (Nat.add_le_add_right h2 1) ?_
  rw [e1]
  clear e1 h2
  have hxl : xl≤n := by omega
  have hHx : Hx≤n := by omega
  have hNn : N≤12*n := by omega
  clear hn
  omega

theorem source_arith (K n G : Nat) (hG : G≤1003436*(n*n)+14382) :
    8*(6*0+24*G+24)+4+1≤(192661056+2*K)*n^2+(2761541+13*K+130009) := by
  have e1 : (192661056+2*K)*n^2=192661056*(n*n)+2*K*(n*n) := by rw [Nat.add_mul,Nat.pow_two]
  rw [e1]
  omega

/-- **Quadratic bit bounds for every reference coordinate.** -/
theorem ref_bits_bound : ∃ cC dC : Nat, Con.RefBitsBound cC dC := by
  obtain ⟨K,hK⟩ := fixed_corner_heights
  refine ⟨192661056+2*K,2761541+13*K+130009,?_⟩
  intro x src H hx o hr v _
  have hr' : Interface.referenceOf Con.relief x (compressionBits (H x))
      (1/power (reliefExponent (H x)))=some o := hr
  obtain ⟨_,hTx,hNx,_,hN,_,hs,hT,_⟩ := Con.source_link x src hx _ _ o hr'
  obtain ⟨cs,hlen,hrun,hcyc,_,_,hsplice⟩ := Con.reference_decomposition x src hx _ _ o hr'
  have hsz := Ext.source_sizes hx
  have hT1 : 1≤srcT x := by rw [←hTx]; exact hT
  -- the common bound
  obtain ⟨n,hn⟩ : ∃ n, n=x.length+H x := ⟨_,rfl⟩
  rw [←hn]
  have hfacet : ∀ f, f∈o.facets → ∀ e, (e=f.p0 ∨ e=f.p1 ∨ e=f.p2) →
      CornerBits ((192661056+2*K)*n^2+(2761541+13*K+130009)) e := by
    intro f hf e he
    rw [hsplice,ConvexUnfolding.SectionD.SourceReferenceSplice.splice_mem] at hf
    rcases hf with hf|hf
    · -- source corner
      have h := macro_source_value_heights 0 0 height_zero o.environment hrun o.compiled.target
        (compressionBits (H x)) o.compiled.weights hN hT hs _ f hf
      have hGle := gradientExponent_le o.compiled.weights.length o.compiled.target (compressionBits (H x))
        _ x.length (H x) (by rw [hNx]; exact hsz.1) (by rw [hNx,hTx]; exact hsz.2) (compressionBits_eq _) rfl
      have hc : Height3 (pointExponent 0 (gradientExponent o.compiled.weights.length o.compiled.target
          (compressionBits (H x)) (initialBits o.compiled.target o.compiled.weights.length
          (compressionBits (H x))))) (e.value 0) := by
        rcases he with rfl|rfl|rfl
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
      have hcb := cornerBits_of_height _ e
        (by rw [SourcePlaneJets.total_jet_reference]; exact hc.1)
        (by rw [SourcePlaneJets.total_jet_reference]; exact hc.2.1)
        (by rw [SourcePlaneJets.total_jet_reference]; exact hc.2.2)
      refine cornerBits_mono _ _ e hcb ?_
      unfold pointExponent normalExponent
      rw [←hn] at hGle
      exact source_arith K n _ hGle
    · -- fixed corner
      obtain ⟨t,f',hf',rfl⟩ := Con.mem_referenceCells_facet cs hlen f (List.mem_of_mem_drop hf)
      have hc : refPt e=(refFacet f').p0 ∨ refPt e=(refFacet f').p1 ∨ refPt e=(refFacet f').p2 := by
        cases t <;> rcases he with rfl|rfl|rfl <;> simp [rotate,cycle,refFacet]
      have h := hK (srcN x) (srcT x) hT1 (reliefExponent (H x)) o.environment hrun _ hcyc f' hf' _ hc
      have hcb := cornerBits_of_height _ e (height_mono h.1 (Nat.le_max_left _ _))
        (height_mono h.2.1 (Nat.le_max_left _ _)) (height_mono h.2.2 (Nat.le_max_right _ _))
      refine cornerBits_mono _ _ e hcb ?_
      have hm : reliefExponent (H x)=2*H x+12 := rfl
      rw [hm]
      exact fixed_arith K n (H x) x.length _ _ _ hn hsz.1 hsz.2 (bitLength_succ_le (srcN x))
  -- the vertex
  unfold Con.refPoint
  cases hve : Con.vertexExpr o v with
  | none =>
    have e0 : Con.vertexE3 o v=⟨0,0,0⟩ := by unfold Con.vertexE3; rw [hve]; rfl
    rw [e0]
    have h0 : Con.ratBits (totalJet (0 : DividedDifference.Expr)).value≤1 := by decide
    refine ⟨?_,?_,?_⟩ <;> exact Nat.le_trans h0 (by omega)
  | some e =>
    have e0 : Con.vertexE3 o v=e := by unfold Con.vertexE3; rw [hve]; rfl
    rw [e0]
    obtain ⟨p,hp,hc⟩ := List.exists_of_findSome?_eq_some hve
    exact hfacet p.2 (List.of_mem_zip hp).2 e (Con.cornerOf_corner p.1 p.2 v e hc)

/-- **Quadratic `size_bounds` from the fixed-part bound alone.** -/
theorem size_bounds_quad_of_fixed (D E : Nat) (hfix : Con.FixedPartBound D E) :
    Con.SizeBoundsQuadStatement := by
  obtain ⟨cC,dC,hbits⟩ := ref_bits_bound
  exact Con.size_bounds_quad_of_split D E _ _ _ _ cC dC hfix source_part_bound hbits

end ConvexUnfolding.SectionI.SizeBounds
