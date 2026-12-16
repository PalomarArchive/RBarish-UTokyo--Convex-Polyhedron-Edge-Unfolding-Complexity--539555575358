module
public import ConvexUnfolding.Nets.Tables.ReliefPacketAxis
public import ConvexUnfolding.Nets.Heights.Monotone

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three nominal source phases lie on a fixed 958-bit lattice
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.RationalHeight

def latticeNat : Nat := footprintDen*rimMultiplier
theorem lattice_cast : (latticeNat:Rat)=latticeDen := Rat.natCast_mul _ _

def phaseDen : Nat := 1624219001899999846725563731312531390033744078352227966698790200882663887888016011196052075157494597352581606690872493948913278276450022558506279072238607881725611815072327017711011754565984407724373274920810141654556015580689266385210299458915965166978115340941645585177266252569393496064

theorem phase_sizes : 0<phaseDen ∧ phaseDen<2^958 ∧ 0<latticeNat ∧ latticeNat<2^790 := by decide +kernel

def refPhase (P : Nat → Q2) (i : Nat) :=
  (sourcePhases P nuC (3*nuC) (nuC*circumC.1) (nuC*circumC.2)
    (3*nuC*circumC.1) (3*nuC*circumC.2)).getD i (0,(0,0))

def fixedPhaseCheck (i : Nat) : Bool :=
  let p := refPhase fpPt i
  [p.1,p.2.1,p.2.2].all fun q => decide (q.den∣phaseDen ∧ -1≤q ∧ q≤1)

private theorem phases_checked : (List.range 3).all fixedPhaseCheck=true := by decide +kernel

theorem scalarBox_of_den {D : Nat} {M q : Rat} (h : q.den∣D) (b : Bounded q M) :
    ScalarBox (D:Rat) M q := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨⟨q.num*(k:Int),?_⟩,b⟩
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,HGT.num_eq_mul_den]
  grind

theorem ScalarBox.dvd {a b : Nat} {x M : Rat} (h : ScalarBox (a:Rat) M x) (hd : a∣b) :
    ScalarBox (b:Rat) M x := by
  obtain ⟨k,rfl⟩ := hd
  rw [Rat.natCast_mul,Rat.mul_comm]
  exact h.multiple k

theorem fixed_phase_grid (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (i : Nat) (hi : i<3) :
    let ph := refPhase (lP P N (layoutOf P N e)) i
    ScalarBox (phaseDen:Rat) 1 ph.1 ∧ VectorBox (phaseDen:Rat) 1 ph.2 := by
  have h0 := lP_small_footprint P N e hP 0 (by decide)
  have h1 := lP_small_footprint P N e hP 1 (by decide)
  have h2 := lP_small_footprint P N e hP 2 (by decide)
  have hb (p : Q2) : bary (lP P N (layoutOf P N e)) p=bary fpPt p := by unfold bary; rw [h0,h1,h2]
  have he : refPhase (lP P N (layoutOf P N e)) i=refPhase fpPt i := by
    simp only [refPhase,sourcePhases,hb,h0,h2]
  intro ph
  dsimp only [ph]
  rw [he]
  have hh := List.all_eq_true.mp phases_checked i (List.mem_range.mpr hi)
  simp only [fixedPhaseCheck,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨scalarBox_of_den hh.1.1 hh.1.2,scalarBox_of_den hh.2.1.1 hh.2.1.2,
    scalarBox_of_den hh.2.2.1 hh.2.2.2⟩

theorem bridge_box (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (D : Nat) (M : Rat) (hM : 1≤M*M)
    (hdv : phaseDen∣D)
    (hg : ∀ q, q<1797 → VectorBox (D:Rat) M (capG P H N (layoutOf P N e) q))
    (i : Nat) (hi : i<3) : PairBound (D:Rat) M 1 (nominalPair P H nuC circumC N e (bridgeFace i)) := by
  let L := layoutOf P N e
  let ph := refPhase (lP P N L) i
  have hh := fixed_phase_grid P N e hP i hi
  have hs0 := lP_small_footprint P N e hP i (by omega)
  have hpt : VectorBox latticeDen 8 (lP P N L i) := by
    rw [hs0]
    obtain ⟨a,b,ha,hb⟩ := fp_grid i
    have hbnd := box_mono _ 2 8 (footprint_box i (by omega)) (by decide)
    exact ⟨⟨⟨a,ha⟩,hbnd.1⟩,⟨⟨b,hb⟩,hbnd.2⟩⟩
  have hrot : phaseDen∣2*D*D := Nat.dvd_trans hdv (Nat.dvd_mul_left _ _)
  have htr : phaseDen∣2*D*D*latticeNat := Nat.dvd_trans hrot (Nat.dvd_mul_right _ _)
  have ho := hh.1.dvd hrot
  have ht0 := hh.2.1.dvd htr
  have ht1 := hh.2.2.dvd htr
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,lattice_cast] at ho ht0 ht1
  have htr' : VectorBox ((2*(D:Rat)*D)*latticeDen) 1 ph.2 := ⟨ht0,ht1⟩
  have hs := vector_strain (hg (bridgeFace i) (Nat.lt_trans (port_faces_upper i hi) (by decide))) hpt
  have ht := vector_sub htr' hs
  unfold nominalPair
  rw [bridge_nominal_coeff P H N hN e hd nuC circumC i hi,Option.getD_some]
  change ScalarBox (2*(D:Rat)*D) (1*(M*M)) ph.1 ∧ VectorBox ((2*(D:Rat)*D)*latticeDen)
    (1*(3*M*M*8)) (sub2 ph.2 (capS P H N L (bridgeFace i) (lP P N L i)))
  exact ⟨ho.mono (by grind),ht.1.mono (by grind),ht.2.mono (by grind)⟩

#print axioms bridge_box
end ConvexUnfolding.SectionK.ReliefPackets
