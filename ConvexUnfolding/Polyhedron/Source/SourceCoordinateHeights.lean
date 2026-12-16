module

public import ConvexUnfolding.Polyhedron.Source.SourceCoefficientHeights
public import ConvexUnfolding.Polyhedron.Source.SourceRootedFan

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Binary-height bounds for actual ordinary source coordinates, normals and
areas. Each source uses two independent reference gradients, so the expansion
bound has no recursion through previously emitted source coordinates. The
separate computed domain theorem establishes partial-evaluation safety. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceCoordinateHeights
open Lean.Grind
open ConvexUnfolding.RationalArea ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.RationalCircuitIdentities (physicalPoint physicalNormal)
open SourceCoefficientHeights SourceRootedFan SourceRootAdapter SourcePlaneLiteral
  SourceFanGeometry SourceReferenceGradients SourceConstructor SourcePlacement SourcePlacementInputs
  PointwiseEvaluation LiteralStellarBirth LiteralBodyCertificate ExprSafety CircuitProgram
  SourceFinitePrecision MacroCircuitLift

def Height3 (B : Nat) (p : Q3) : Prop := Height B p.x ∧ Height B p.y ∧ Height B p.z
def FacetHeights (B : Nat) (u : Rat) (f : EFacet) : Prop :=
  Height3 B (f.p0.value u) ∧ Height3 B (f.p1.value u) ∧
    Height3 B (f.p2.value u) ∧ Height3 B (f.normal.value u)

theorem height3_mono (A B : Nat) (p : Q3) (hp : Height3 A p) (hAB : A≤B) : Height3 B p :=
  ⟨height_mono hp.1 hAB,height_mono hp.2.1 hAB,height_mono hp.2.2 hAB⟩

def normalExponent (U G : Nat) : Nat := 6*U+24*G+24
def pointExponent (U G : Nat) : Nat := 8*normalExponent U G+4
def physicalExponent (S G : Nat) : Nat := 97*S+192*G+196
def areaExponent (S G : Nat) : Nat := 864*S+1728*G+1770

theorem four_height : Height 2 (4:Rat) := by unfold Height; decide +kernel

theorem normalValue_heights (U G : Nat) (u gx gy : Rat)
    (hu : Height U u) (hx : Height G gx) (hy : Height G gy) :
    Height3 (normalExponent U G) (normalValue u gx gy) := by
  let q := gx*gx+gy*gy
  let f := 1-u*q/4
  let z := u*q*f*f/4
  have hq : Height (4*G+1) q := gradient_square_height G (gx,gy) hx hy
  have hf : Height (U+4*G+4) f := height_mono
    (height_sub height_one (height_div (height_mul hu hq) four_height)) (by omega)
  have hz : Height (3*U+12*G+11) z := height_mono
    (height_div (height_mul (height_mul (height_mul hu hq) hf) hf) four_height) (by omega)
  have hd : Height (3*U+12*G+12) (1+z) := height_mono (height_add height_one hz) (by omega)
  have hnx := height_div (height_mul hx hf) hd
  have hny := height_div (height_mul hy hf) hd
  have hnz := height_div (height_sub height_one hz) hd
  change Height3 (normalExponent U G) ⟨gx*f/(1+z),gy*f/(1+z),(1-z)/(1+z)⟩
  exact ⟨height_mono hnx (by unfold normalExponent; omega),
    height_mono hny (by unfold normalExponent; omega),
    height_mono hnz (by unfold normalExponent; omega)⟩

theorem intersectionValue_heights (B : Nat) (a b : Q3) (ha : Height3 B a) (hb : Height3 B b) :
    Height3 (8*B+4) (intersectionValue a b) := by
  have hd := height_sub (height_mul ha.2.1 hb.2.2) (height_mul ha.2.2 hb.2.1)
  have hr := height_div (height_neg ha.1) height_two
  have ht := height_div (height_neg hb.1) height_two
  have hy := height_div (height_sub (height_mul hr hb.2.2) (height_mul ha.2.2 ht)) hd
  have hz := height_div (height_sub (height_mul ha.2.1 ht) (height_mul hr hb.2.1)) hd
  exact ⟨height_mono half_height (by omega),height_mono hy (by omega),height_mono hz (by omega)⟩

theorem sourcePoint_heights (U G : Nat) (u gx gy hx hy : Rat)
    (hu : Height U u) (hgx : Height G gx) (hgy : Height G gy)
    (hhx : Height G hx) (hhy : Height G hy) :
    Height3 (pointExponent U G) ((sourcePoint gx gy hx hy).value u) := by
  rw [sourcePoint_value]
  exact intersectionValue_heights _ _ _ (normalValue_heights U G u gx gy hu hgx hgy)
    (normalValue_heights U G u hx hy hu hhx hhy)

theorem normal_heights (U G : Nat) (u gx gy : Rat)
    (hu : Height U u) (hx : Height G gx) (hy : Height G gy) :
    Height3 (pointExponent U G) ((normal gx gy).value u) := by
  rw [normal_value]
  exact height3_mono _ _ _ (normalValue_heights U G u gx gy hu hx hy)
    (by unfold pointExponent; omega)

theorem reflectX_heights (B : Nat) (u : Rat) (n : E3) (hn : Height3 B (n.value u)) :
    Height3 B ((reflectX n).value u) := by
  rw [reflectX_value]
  exact ⟨height_neg hn.1,hn.2.1,hn.2.2⟩

theorem rootedFan_heights (U G : Nat) (u : Rat) (a b p : E3) (g : Gradient) (gs : List Gradient)
    (hu : Height U u) (ha : Height3 (pointExponent U G) (a.value u))
    (hb : Height3 (pointExponent U G) (b.value u)) (hp : Height3 (pointExponent U G) (p.value u))
    (hg : ∀t, t∈g::gs → Height G t.1 ∧ Height G t.2) :
    ∀f, f∈rootedFan a b p g gs → FacetHeights (pointExponent U G) u f := by
  induction gs generalizing p g with
  | nil =>
    have hgn := hg g (by simp)
    have hn := normal_heights U G u g.1 g.2 hu hgn.1 hgn.2
    intro f hf
    have he : f=rootedBase a b p (normal g.1 g.2) := List.mem_singleton.mp hf
    subst f
    exact ⟨ha,hb,hp,hn⟩
  | cons h hs ih =>
    have hgn := hg g (by simp)
    have hhn := hg h (by simp)
    let t := sourcePoint g.1 g.2 h.1 h.2
    let n := normal g.1 g.2
    have hpoint := sourcePoint_heights U G u g.1 g.2 h.1 h.2 hu hgn.1 hgn.2 hhn.1 hhn.2
    have hn := normal_heights U G u g.1 g.2 hu hgn.1 hgn.2
    have ht := ih t h hpoint (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    intro f hf
    change f∈rootedLeft a p t n::rootedRight b p t n::rootedFan a b t h hs at hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨hp,ha,hpoint,hn⟩
    · rcases List.mem_cons.mp hf with rfl|hf
      · exact ⟨hb,hp,hpoint,reflectX_heights _ u n hn⟩
      · exact ht f hf

theorem macro_root_heights (B : Nat) (hB : 121≤B) (env : List Node)
    (hr : run [] MacroCircuitData.program=some env) (u : Rat) :
    Height3 B ((macroRoot0 env).value u) ∧ Height3 B ((macroRoot1 env).value u) ∧
      Height3 B ((macroRoot2 env).value u) := by
  have hv := macro_roots_value env hr u
  rw [hv.1,hv.2.1,hv.2.2.1,root0_value,root1_value,flatRoot_value]
  have hz := height_mono height_zero (Nat.zero_le B)
  have ho := height_mono height_one (Nat.zero_le B)
  have hh := height_mono half_height (show 1≤B by omega)
  exact ⟨⟨hz,hz,hz⟩,⟨ho,hz,hz⟩,⟨hh,height_mono rootY_height hB,hz⟩⟩

/-- Actual compiled coefficients and actual macro corner payloads satisfy
the independent expansion bound. Source count enters only the already proved
reference-gradient bound G, not a recursive point-expression expansion. -/
theorem macro_source_value_heights (U : Nat) (u : Rat) (hu : Height U u)
    (env : List Node) (hr : run [] MacroCircuitData.program=some env)
    (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hs : weights.sum=3*T) (bits : Nat) :
    ∀f, f∈macroSourceFan env T L weights bits →
      FacetHeights (pointExponent U (gradientExponent weights.length T L bits)) u f := by
  let G := gradientExponent weights.length T L bits
  have hrts := macro_root_heights (pointExponent U G)
    (by unfold pointExponent normalExponent; omega) env hr u
  apply rootedFan_heights U G u _ _ _ _ _ hu hrts.1 hrts.2.1 hrts.2.2
  rw [←referenceGradients_decomposition]
  exact source_gradient_coefficients T L weights hN hT hs bits

theorem physicalPoint_height (S B : Nat) (s : Rat) (p : Q3)
    (hs : Height S s) (hp : Height3 B p) : Height3 (S+B) (physicalPoint s p) :=
  ⟨height_mono hp.1 (by omega),height_mono hp.2.1 (by omega),height_mul hs hp.2.2⟩

theorem physicalNormal_height (S B : Nat) (s : Rat) (n : Q3)
    (hs : Height S s) (hn : Height3 B n) : Height3 (S+B) (physicalNormal s n) :=
  ⟨height_mul hs hn.1,height_mul hs hn.2.1,height_mono hn.2.2 (by omega)⟩

theorem physicalArea_height (B : Nat) (u : Rat) (f : EFacet) (hf : FacetHeights B u f) :
    Height (9*B+6) (value u (physicalArea f)) := by
  have hex := height_sub hf.2.1.1 hf.1.1
  have hey := height_sub hf.2.1.2.1 hf.1.2.1
  have hgx := height_sub hf.2.2.1.1 hf.1.1
  have hgy := height_sub hf.2.2.1.2.1 hf.1.2.1
  have hnum := height_sub (height_mul hex hgy) (height_mul hey hgx)
  have hden := height_mul height_two hf.2.2.2.2.2
  have h := height_div hnum hden
  have h' := height_mono h (show ((B+B+1)+(B+B+1)+((B+B+1)+(B+B+1))+1)+(1+B)≤9*B+6 by omega)
  simpa only [physicalArea,E3.sub,value_div,value_sub,value_mul,value_two,E3.value] using h'

/-- At u=s², actual emitted spatial points, unit normals and rational areas
have explicit affine binary-height exponents in the squeeze and reference
gradient heights. This is a size theorem, not a domain-safety substitute. -/
theorem macro_source_physical_heights (S : Nat) (s : Rat) (hS : Height S s)
    (env : List Node) (hr : run [] MacroCircuitData.program=some env)
    (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hs : weights.sum=3*T) :
    let bits := initialBits T weights.length L
    let G := gradientExponent weights.length T L bits
    ∀f, f∈macroSourceFan env T L weights bits →
      (∀p, p∈[f.p0,f.p1,f.p2] → Height3 (physicalExponent S G) (physicalPoint s (p.value (s*s)))) ∧
      Height3 (physicalExponent S G) (physicalNormal s (f.normal.value (s*s))) ∧
      Height (areaExponent S G) (value (s*s) (physicalArea f)) := by
  dsimp only
  intro f hf
  have hu := height_mul hS hS
  have h := macro_source_value_heights (S+S) (s*s) hu env hr T L weights hN hT hs
    (initialBits T weights.length L) f hf
  have hb : S+pointExponent (S+S) (gradientExponent weights.length T L (initialBits T weights.length L))≤
      physicalExponent S (gradientExponent weights.length T L (initialBits T weights.length L)) := by
    unfold pointExponent normalExponent physicalExponent
    omega
  refine ⟨?_,height3_mono _ _ _ (physicalNormal_height S _ s _ hS h.2.2.2) hb,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact height3_mono _ _ _ (physicalPoint_height S _ s _ hS h.1) hb
    · exact height3_mono _ _ _ (physicalPoint_height S _ s _ hS h.2.1) hb
    · exact height3_mono _ _ _ (physicalPoint_height S _ s _ hS h.2.2.1) hb
  · exact height_mono (physicalArea_height _ (s*s) f h) (by
      unfold pointExponent normalExponent areaExponent
      omega)

end ConvexUnfolding.SectionC.SourceCoordinateHeights
