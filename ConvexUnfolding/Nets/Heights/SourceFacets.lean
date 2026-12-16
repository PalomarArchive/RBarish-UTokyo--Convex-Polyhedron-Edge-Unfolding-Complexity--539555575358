module

public import ConvexUnfolding.Nets.Heights.LinAnnotate
public import ConvexUnfolding.Polyhedron.Source.SourceCoordinateHeights
public import ConvexUnfolding.Nets.Heights.CoeffHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# SB1, source part: annotation bounds for every facet of the actual source fan

Module `ConvexUnfolding.Nets.Heights.SourceFacets`,
namespace `ConvexUnfolding.SectionI.SizeBounds`.

Method (one per-cell program, induction over the cells). Every facet of the actual source fan
`macroSourceFan` is one of six literal shapes (left/right facet whose previous corner is the macro
root `r2` or a source point, and the base facet), built from the literal macro roots
(`macro_root_shapes`), the literal source planes `normal gx gy` and the two-plane source points
`sourcePoint gx gy hx hy` (no recursion through earlier source points). The linear abstract
annotator of `ConvexUnfolding.Nets.Heights.LinAnnotate` is evaluated once per shape (`rfl`, the result depends only on
the shape): with leaf height `B`, every certificate record of every shape has domain
`≤ 622·B + 326` and second exponent `≤ 300·B + 262` (`shape_*`). Induction over the fan
(`rootedFan_shapes`) and the inherited reference-gradient height bound
(`SourceCoefficientHeights.source_gradient_coefficients`, leaf height `B = 4G+1`,
`G = gradientExponent N T L bits`) give the quadratic bound.

Compared with ANALYTIC_AND_AREA §4.2–4.3 (pivot `> 2^-240/(5T)`, `hd ≤ 244+LT`,
`hA ≤ L+LT+LN+144`, `G = 0`): those sharp *linear* bounds are not used. Every reciprocal exponent
is bounded instead by the binary height of the exact jet value at `0`, which is quadratic in
`|x|+H` because the reference heights are (`G = Θ(N·L)`); this suffices for the quadratic
`SourcePartBound`.

**Proved:** `source_part_bound : Con.SourcePartBound 2500000000 36000000 1210000000 17300000`
(no hypotheses). -/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.DividedDifference ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.LiteralBodyCertificate ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.SourcePlaneLiteral ConvexUnfolding.SectionC.SourceRootAdapter
open ConvexUnfolding.SectionC.SourceRootedFan ConvexUnfolding.SectionC.SourceFanGeometry
open ConvexUnfolding.SectionC.SourceReferenceGradients ConvexUnfolding.SectionC.SourceCoefficientHeights
open ConvexUnfolding.SectionC.SourceConstructor ConvexUnfolding.SectionC.SourceFinitePrecision
open ConvexUnfolding.SectionC.SourcePlacement (rootY)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength compressionBits rowGapExponent reliefExponent)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Leaf lemmas -/

theorem leaves_mul' (B : Nat) (a b : Expr) : Leaves B (a*b) ↔ Leaves B a ∧ Leaves B b := Iff.rfl
theorem leaves_add' (B : Nat) (a b : Expr) : Leaves B (a+b) ↔ Leaves B a ∧ Leaves B b := Iff.rfl
theorem leaves_sub' (B : Nat) (a b : Expr) : Leaves B (a-b) ↔ Leaves B a ∧ Leaves B b := Iff.rfl
theorem leaves_div' (B : Nat) (a b : Expr) : Leaves B (a/b) ↔ Leaves B a ∧ Leaves B b := Iff.rfl
theorem leaves_neg' (B : Nat) (a : Expr) : Leaves B (-a) ↔ Leaves B a := Iff.rfl
theorem leaves_const' (B : Nat) (q : Rat) : Leaves B (Expr.const q) ↔ Height B q := Iff.rfl
theorem leaves_param' (B : Nat) : Leaves B Expr.param ↔ True := Iff.rfl
theorem leaves_zero' (B : Nat) : Leaves B (0 : Expr) ↔ Height B ((0 : Nat) : Rat) := Iff.rfl
theorem leaves_one' (B : Nat) : Leaves B (1 : Expr) ↔ Height B ((1 : Nat) : Rat) := Iff.rfl
theorem leaves_two' (B : Nat) : Leaves B (2 : Expr) ↔ Height B ((2 : Nat) : Rat) := Iff.rfl
theorem leaves_four' (B : Nat) : Leaves B (4 : Expr) ↔ Height B ((4 : Nat) : Rat) := Iff.rfl

theorem height_small (B n : Nat) (hn : n≤4) (hB : 2≤B) : Height B ((n : Nat) : Rat) := by
  apply height_natCast
  have : 4≤2^B := Nat.le_trans (by decide : 4≤2^2) (Nat.pow_le_pow_right (by decide) hB)
  omega

/-- Leaf hypothesis of one reference gradient. -/
def LeafGrad (B : Nat) (gx gy : Rat) : Prop := Height B gx ∧ Height B gy ∧ Height B (gx*gx+gy*gy)

theorem leaves_normal (B : Nat) (hB : 2≤B) (gx gy : Rat) (h : LeafGrad B gx gy) :
    Leaves B (normal gx gy).x ∧ Leaves B (normal gx gy).y ∧ Leaves B (normal gx gy).z := by
  have h0 := height_small B 0 (by decide) hB
  have h1 := height_small B 1 (by decide) hB
  have h4 := height_small B 4 (by decide) hB
  simp only [normal,leaves_mul',leaves_add',leaves_sub',leaves_div',leaves_const',
    leaves_param',leaves_one',leaves_four',h.1,h.2.1,h.2.2,h1,h4,and_self]

theorem leaves_reflectX (B : Nat) (n : E3) (h : Leaves B n.x ∧ Leaves B n.y ∧ Leaves B n.z) :
    Leaves B (reflectX n).x ∧ Leaves B (reflectX n).y ∧ Leaves B (reflectX n).z := h

theorem leaves_intersection (B : Nat) (hB : 2≤B) (a b : E3) (na : Leaves B a.x ∧ Leaves B a.y ∧ Leaves B a.z)
    (nb : Leaves B b.x ∧ Leaves B b.y ∧ Leaves B b.z) :
    Leaves B (intersection a b).x ∧ Leaves B (intersection a b).y ∧ Leaves B (intersection a b).z := by
  have h0 := height_small B 0 (by decide) hB
  have h2 := height_small B 2 (by decide) hB
  have hhalf : Height B ((1:Rat)/2) := height_mono half_height (by omega)
  simp only [intersection,planeDet,leaves_mul',leaves_add',leaves_sub',leaves_div',
    leaves_neg',leaves_const',leaves_param',leaves_zero',leaves_two',h0,h2,hhalf,na,nb,and_self]

theorem leaves_sourcePoint (B : Nat) (hB : 2≤B) (gx gy hx hy : Rat) (hg : LeafGrad B gx gy)
    (hh : LeafGrad B hx hy) :
    Leaves B (sourcePoint gx gy hx hy).x ∧ Leaves B (sourcePoint gx gy hx hy).y ∧
      Leaves B (sourcePoint gx gy hx hy).z :=
  leaves_intersection B hB _ _ (leaves_normal B hB gx gy hg) (leaves_normal B hB hx hy hh)

theorem leaves_literalRoots (B : Nat) (hB : 121≤B) :
    (Leaves B literalRoot0.x ∧ Leaves B literalRoot0.y ∧ Leaves B literalRoot0.z) ∧
    (Leaves B literalRoot1.x ∧ Leaves B literalRoot1.y ∧ Leaves B literalRoot1.z) ∧
    (Leaves B literalRoot2.x ∧ Leaves B literalRoot2.y ∧ Leaves B literalRoot2.z) := by
  have h0 : Height B 0 := height_mono height_zero (Nat.zero_le _)
  have h1 : Height B 1 := height_mono height_one (Nat.zero_le _)
  have hhalf : Height B ((1:Rat)/2) := height_mono half_height (by omega)
  have hy : Height B rootY := height_mono rootY_height hB
  simp only [literalRoot0,literalRoot1,literalRoot2,padded,scaffold,Leaves,h0,h1,hhalf,hy,and_self]

/-! ## The six facet shapes -/

theorem leavesF_of (B : Nat) (hB : 2≤B) (f : EFacet)
    (h0 : Leaves B f.p0.x ∧ Leaves B f.p0.y ∧ Leaves B f.p0.z)
    (h1 : Leaves B f.p1.x ∧ Leaves B f.p1.y ∧ Leaves B f.p1.z)
    (h2 : Leaves B f.p2.x ∧ Leaves B f.p2.y ∧ Leaves B f.p2.z)
    (hn : Leaves B f.normal.x ∧ Leaves B f.normal.y ∧ Leaves B f.normal.z) : LeavesF B f := by
  have ht := height_small B 2 (by decide) hB
  refine ⟨fun e he => ?_,fun e he => ?_,?_⟩
  · simp only [coordExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2
  · simp only [normalExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2
  · simp only [physicalArea,E3.sub,leaves_mul',leaves_sub',leaves_div',leaves_two',ht,h0,h1,h2,hn,
      and_self]

/-- The leaf hypothesis and the abstract bounds of one facet. -/
def ShapeOK (B : Nat) (f : EFacet) : Prop :=
  LeavesF B f ∧ (facetD f).a≤622 ∧ (facetD f).b≤326 ∧ (facetE f).a≤300 ∧ (facetE f).b≤262 ∧
    (regLA f).a≤4245 ∧ (regLA f).b≤1706

/-- The previous corner of a fan step: the macro root `r2` or a two-plane source point. -/
def PrevOK (B : Nat) (p : E3) : Prop :=
  p=literalRoot2 ∨ ∃ a b c d, LeafGrad B a b ∧ LeafGrad B c d ∧ p=sourcePoint a b c d

theorem prev_leaves (B : Nat) (hB : 121≤B) (p : E3) (hp : PrevOK B p) :
    Leaves B p.x ∧ Leaves B p.y ∧ Leaves B p.z := by
  rcases hp with rfl|⟨a,b,c,d,hab,hcd,rfl⟩
  · exact (leaves_literalRoots B hB).2.2
  · exact leaves_sourcePoint B (by omega) a b c d hab hcd

set_option maxRecDepth 40000 in
theorem shape_left (B : Nat) (hB : 121≤B) (p : E3) (hp : PrevOK B p) (a b c d : Rat)
    (hab : LeafGrad B a b) (hcd : LeafGrad B c d) :
    ShapeOK B (rootedLeft literalRoot0 p (sourcePoint a b c d) (normal a b)) := by
  have hl := leavesF_of B (by omega) (rootedLeft literalRoot0 p (sourcePoint a b c d) (normal a b))
    (prev_leaves B hB p hp) (leaves_literalRoots B hB).1 (leaves_sourcePoint B (by omega) a b c d hab hcd)
    (leaves_normal B (by omega) a b hab)
  refine ⟨hl,?_⟩
  rcases hp with rfl|⟨e,f,a',b',_,_,rfl⟩
  · have e1 : facetD (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨374,244⟩ :=
      (show facetD (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=facetD (rootedLeft literalRoot0 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨300,262⟩ :=
      (show facetE (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=facetE (rootedLeft literalRoot0 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨1559,648⟩ := by
      rw [regLA_erase,(show (certExprs (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedLeft literalRoot0 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide
  · have e1 : facetD (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨622,326⟩ :=
      (show facetD (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=facetD (rootedLeft literalRoot0 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨300,262⟩ :=
      (show facetE (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=facetE (rootedLeft literalRoot0 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨4245,1706⟩ := by
      rw [regLA_erase,(show (certExprs (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedLeft literalRoot0 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide

set_option maxRecDepth 40000 in
theorem shape_right (B : Nat) (hB : 121≤B) (p : E3) (hp : PrevOK B p) (a b c d : Rat)
    (hab : LeafGrad B a b) (hcd : LeafGrad B c d) :
    ShapeOK B (rootedRight literalRoot1 p (sourcePoint a b c d) (normal a b)) := by
  have hl := leavesF_of B (by omega) (rootedRight literalRoot1 p (sourcePoint a b c d) (normal a b))
    (leaves_literalRoots B hB).2.1 (prev_leaves B hB p hp) (leaves_sourcePoint B (by omega) a b c d hab hcd)
    (leaves_reflectX B _ (leaves_normal B (by omega) a b hab))
  refine ⟨hl,?_⟩
  rcases hp with rfl|⟨e,f,a',b',_,_,rfl⟩
  · have e1 : facetD (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨374,244⟩ :=
      (show facetD (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=facetD (rootedRight literalRoot1 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨300,262⟩ :=
      (show facetE (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=facetE (rootedRight literalRoot1 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨1559,648⟩ := by
      rw [regLA_erase,(show (certExprs (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedRight literalRoot1 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide
  · have e1 : facetD (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨498,285⟩ :=
      (show facetD (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=facetD (rootedRight literalRoot1 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨300,262⟩ :=
      (show facetE (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=facetE (rootedRight literalRoot1 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨2902,1177⟩ := by
      rw [regLA_erase,(show (certExprs (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedRight literalRoot1 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide

set_option maxRecDepth 40000 in
theorem shape_base (B : Nat) (hB : 121≤B) (p : E3) (hp : PrevOK B p) (a b : Rat) (hab : LeafGrad B a b) :
    ShapeOK B (rootedBase literalRoot0 literalRoot1 p (normal a b)) := by
  have hl := leavesF_of B (by omega) (rootedBase literalRoot0 literalRoot1 p (normal a b))
    (leaves_literalRoots B hB).1 (leaves_literalRoots B hB).2.1 (prev_leaves B hB p hp)
    (leaves_normal B (by omega) a b hab)
  refine ⟨hl,?_⟩
  rcases hp with rfl|⟨e,f,a',b',_,_,rfl⟩
  · have e1 : facetD (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=⟨107,110⟩ :=
      (show facetD (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=facetD (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=⟨1,5⟩ :=
      (show facetE (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=facetE (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=⟨216,158⟩ := by
      rw [regLA_erase,(show (certExprs (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))).map erase=(certExprs (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide
  · have e1 : facetD (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=⟨374,244⟩ :=
      (show facetD (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=facetD (rootedBase literalRoot0 literalRoot1 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e2 : facetE (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=⟨300,262⟩ :=
      (show facetE (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=facetE (rootedBase literalRoot0 literalRoot1 (sourcePoint 0 0 0 0) (normal 0 0)) from rfl).trans (by decide)
    have e3 : regLA (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=⟨1559,648⟩ := by
      rw [regLA_erase,(show (certExprs (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))).map erase=(certExprs (rootedBase literalRoot0 literalRoot1 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←regLA_erase]; decide
    rw [e1,e2,e3]; decide

/-- **Induction over the source cells.** -/
theorem rootedFan_shapes (B : Nat) (hB : 121≤B) : ∀ (gs : List Gradient) (p : E3) (g : Gradient),
    PrevOK B p → (∀ t, t∈g::gs → LeafGrad B t.1 t.2) →
    ∀ f, f∈rootedFan literalRoot0 literalRoot1 p g gs → ShapeOK B f
  | [], p, g, hp, hg, f, hf => by
    simp only [rootedFan,List.mem_singleton] at hf
    subst hf
    exact shape_base B hB p hp g.1 g.2 (hg g List.mem_cons_self)
  | h::hs, p, g, hp, hg, f, hf => by
    have hgg := hg g List.mem_cons_self
    have hhh := hg h (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [rootedFan,List.mem_cons] at hf
    rcases hf with rfl|rfl|hf
    · exact shape_left B hB p hp g.1 g.2 h.1 h.2 hgg hhh
    · exact shape_right B hB p hp g.1 g.2 h.1 h.2 hgg hhh
    · exact rootedFan_shapes B hB hs _ h (Or.inr ⟨g.1,g.2,h.1,h.2,hgg,hhh,rfl⟩)
        (fun t ht => hg t (List.mem_cons_of_mem _ ht)) f hf

/-! ## Arithmetic: the leaf height is quadratic in `|x| + H` -/

theorem bitLength_le_self (n : Nat) : bitLength n≤n+1 :=
  bitLength_le_of_le n n (Nat.le_of_lt Nat.lt_two_pow_self)

theorem gradientExponent_le (N T L bits xl Hh : Nat) (hN : N≤12*xl) (hLT : bitLength T≤2*N)
    (hL : L=545*Hh+3329) (hbits : bits=initialBits T N L) :
    gradientExponent N T L bits≤1003436*((xl+Hh)*(xl+Hh))+14382 := by
  have hLN := bitLength_le_self N
  have hc : coordinateExponent N T L≤593*(xl+Hh)+3594 := by unfold coordinateExponent; omega
  have hb : bits≤4648*(xl+Hh)+28688 := by subst hbits; unfold initialBits; omega
  have hX : 2*coordinateExponent N T L+bits+1≤5834*(xl+Hh)+35877 := by omega
  have hN' : N≤12*(xl+Hh) := by omega
  have hm := Nat.mul_le_mul hN' hX
  have hexp : 12*(xl+Hh)*(5834*(xl+Hh)+35877)=70008*((xl+Hh)*(xl+Hh))+430524*(xl+Hh) := by
    generalize xl+Hh=n
    have h1 : n*(5834*n)=5834*(n*n) := Nat.mul_left_comm _ _ _
    rw [Nat.mul_add,Nat.mul_assoc,h1]; omega
  have hnn : xl+Hh≤(xl+Hh)*(xl+Hh) := Nat.le_mul_self _
  unfold gradientExponent referenceHeightExponent
  omega

theorem compressionBits_eq (H : Nat) : compressionBits H=545*H+3329 := by
  unfold compressionBits rowGapExponent reliefExponent; omega

/-! ## SB1, source part -/

/-- Common setup: the actual source fan is checked, its leaf height is `4G+1` with `G` quadratic,
and every facet has one of the six shapes. -/
theorem source_setup (x : W) (src : BinarySource.Source) (H : W → Nat) (hx : BinarySource.parse x=some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    ∃ G cert, checkBody (macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))))=some cert ∧
      G≤1003436*((x.length+H x)*(x.length+H x))+14382 ∧
      ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) → ShapeOK (4*G+1) g := by
  have hr' : Interface.referenceOf Con.relief x (compressionBits (H x))
      (1/power (reliefExponent (H x)))=some o := hr
  obtain ⟨_,hTx,hNx,_,hN,hw,hs,hT,_⟩ := Con.source_link x src hx _ _ o hr'
  obtain ⟨o',h1,_,_,_,hrun,_⟩ := Con.construct_spec x src hx (compressionBits (H x))
    (1/power (reliefExponent (H x)))
  have e : o'=o := Option.some.inj (h1.symm.trans hr')
  subst e
  obtain ⟨cert,hc,_⟩ := macro_source_spatial_certificate o'.environment hrun o'.compiled.target
    (compressionBits (H x)) o'.compiled.weights hN hT hw hs
  have hgrad := source_gradient_coefficients o'.compiled.target (compressionBits (H x)) o'.compiled.weights
    hN hT hs (initialBits o'.compiled.target o'.compiled.weights.length (compressionBits (H x)))
  rw [referenceGradients_decomposition] at hgrad
  have hsz := Ext.source_sizes hx
  have hGle := gradientExponent_le o'.compiled.weights.length o'.compiled.target (compressionBits (H x))
    _ x.length (H x) (by rw [hNx]; exact hsz.1) (by rw [hNx,hTx]; exact hsz.2) (compressionBits_eq _) rfl
  generalize hG : gradientExponent o'.compiled.weights.length o'.compiled.target (compressionBits (H x))
    (initialBits o'.compiled.target o'.compiled.weights.length (compressionBits (H x)))=G at hgrad hGle
  have hB : 121≤4*G+1 := by
    rw [←hG]; unfold gradientExponent coordinateExponent; omega
  refine ⟨G,cert,hc,hGle,fun g hg => ?_⟩
  have hleaf : ∀ t, t∈firstGradient (rootY,0) (sourceHeights o'.compiled.target (compressionBits (H x))
      o'.compiled.weights (initialBits o'.compiled.target o'.compiled.weights.length (compressionBits (H x))))::
      tailGradients (rootY,0) (sourceHeights o'.compiled.target (compressionBits (H x))
      o'.compiled.weights (initialBits o'.compiled.target o'.compiled.weights.length (compressionBits (H x)))) →
      LeafGrad (4*G+1) t.1 t.2 := by
    intro t ht
    have h := hgrad t ht
    exact ⟨height_mono h.1 (by omega),height_mono h.2 (by omega),gradient_square_height G t h.1 h.2⟩
  rw [macroSourceFan,(macro_root_shapes _ hrun).1,(macro_root_shapes _ hrun).2.1,
    (macro_root_shapes _ hrun).2.2.1] at hg
  exact rootedFan_shapes (4*G+1) hB _ _ _ (Or.inl rfl) hleaf g hg

theorem lin_ev_le (l : Lin) (a b B : Nat) (ha : l.a≤a) (hb : l.b≤b) : l.ev B≤a*B+b := by
  unfold Lin.ev; have := Nat.mul_le_mul_right B ha; omega

/-- **`SourcePartBound` (SB1, source part).** Every facet of the actual source fan of
`reference H x` satisfies `FacetBound (2500000000·n² + 36000000) (1210000000·n² + 17300000)`,
`n = |x| + H x`. -/
theorem source_part_bound : Con.SourcePartBound 2500000000 36000000 1210000000 17300000 := by
  intro x src H hx o hr g hg
  obtain ⟨G,cert,hc,hGle,hsh⟩ := source_setup x src H hx o hr
  have hs := hsh g hg
  have hfb := facetBound_of_LA _ cert hc g hg (4*G+1) hs.1
  have hD := lin_ev_le _ _ _ (4*G+1) hs.2.1 hs.2.2.1
  have hE := lin_ev_le _ _ _ (4*G+1) hs.2.2.2.1 hs.2.2.2.2.1
  refine Con.facetBound_mono _ _ _ _ g hfb ?_ ?_
  · rw [Nat.pow_two]; omega
  · rw [Nat.pow_two]; omega

/-- **Register-level bounds for the source part** (REG2's `NodesFit0` / `AnnFit`, source facets):
every subcircuit `t` of every certificate circuit (9 corner coordinates, 3 normal components, the
physical area) of every facet of the actual source fan has value at `u = 0` of binary height
`≤ 17040000000·n² + 244300000`, and every successful annotation of `t` has jet value and slope of that
height and majorant exponents and domain at most that number (`AnnBound`). -/
theorem source_register_bound : ∀ x src (H : W → Nat), BinarySource.parse x=some src →
    ∀ o, Con.reference H x=some o →
    ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) →
    ∀ e, e∈certExprs g → ∀ t, t∈subs e →
      Height (17040000000*(x.length+H x)^2+244300000) (PointwiseEvaluation.value 0 t) ∧
      ∀ a, annotate t=some a → AnnBound (17040000000*(x.length+H x)^2+244300000) a := by
  intro x src H hx o hr g hg e he t ht
  obtain ⟨G,_,_,hGle,hsh⟩ := source_setup x src H hx o hr
  have hs := hsh g hg
  have hR := lin_ev_le _ _ _ (4*G+1) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2
  have hK : (regLA g).ev (4*G+1)≤17040000000*(x.length+H x)^2+244300000 := by
    rw [Nat.pow_two]; omega
  obtain ⟨h1,h2⟩ := register_bound (4*G+1) g hs.1 e he t ht
  refine ⟨height_mono h1 hK,fun a ha => ?_⟩
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := h2 a ha
  exact ⟨height_mono a1 hK,height_mono a2 hK,mb_mono a3 hK,mb_mono a4 hK,mb_mono a5 hK,Nat.le_trans a6 hK⟩

end ConvexUnfolding.SectionI.SizeBounds
