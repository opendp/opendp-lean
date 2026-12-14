module

public import OpenDP.Measurements.Vector

@[expose] public section

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- The integer sampler is evaluated at an exact embedding of Nat. The
    final release map clamps to the unsigned carrier, including zero. -/
def liftNatNoise {M : Type} [Metric M]
    [MetricSpace (IntDomain Int) M] [MetricSpace (IntDomain Nat) M]
    (domain : IntDomain Nat) (metric : M)
    (m : Measurement (IntDomain Int) M Int)
    (hm : m.inputDomain = {})
    (hc : MetricSpace.compatible domain metric)
    (sound : ∀ (x y : Nat) d, MetricSpace.close domain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric (Int.ofNat x) (Int.ofNat y) d) :
    Measurement (IntDomain Nat) M Nat :=
  let f : Transformation (IntDomain Nat) M (IntDomain Int) M := {
    inputDomain := domain
    inputMetric := metric
    outputDomain := m.inputDomain
    outputMetric := m.inputMetric
    eval := Int.ofNat
    map := id
    inputCompatible := hc
    outputCompatible := m.inputCompatible
    valid := by
      intro x _
      rw [hm]
      exact ⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩
    stable x y d _ _ h := sound x y d h }
  (thenMeasurementCompatible f m rfl rfl).postprocess (unsignedRelease domain)

def makeNatLaplace (domain : IntDomain Nat) (metric : AbsoluteDistance Nat)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Nat) (AbsoluteDistance Nat) Nat :=
  liftNatNoise domain metric (makeDiscreteLaplace {} metric num den hn hd)
    rfl True.intro (by
      intro x y d h
      change x ≤ y+d ∧ y ≤ x+d at h
      change (x : Int) ≤ (y : Int)+(d : Int) ∧ (y : Int) ≤ (x : Int)+(d : Int)
      omega)

def makeNatGaussian (domain : IntDomain Nat) (metric : AbsoluteDistance Nat)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Nat) (AbsoluteDistance Nat) Nat :=
  liftNatNoise domain metric (makeDiscreteGaussian {} metric num den hn hd)
    rfl True.intro (by
      intro x y d h
      change x ≤ y+d ∧ y ≤ x+d at h
      change (x : Int) ≤ (y : Int)+(d : Int) ∧ (y : Int) ≤ (x : Int)+(d : Int)
      omega)

def makeNatLaplaceFloatDistance (domain : IntDomain Nat) (metric : AbsoluteDistance Float)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Nat) (AbsoluteDistance Float) Nat :=
  (makeNatLaplace domain .unit num den hn hd).withDistance metric integralFloatRadius True.intro
    (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)

def makeNatGaussianFloatDistance (domain : IntDomain Nat) (metric : AbsoluteDistance Float)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Nat) (AbsoluteDistance Float) Nat :=
  (makeNatGaussian domain .unit num den hn hd).withDistance metric integralFloatRadius True.intro
    (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)

/-- The coordinate embedding and release conversion are deterministic.
    The underlying vector mechanism has no extra integer postprocessing. -/
def liftNatVectorNoise {M : Type} [Metric M]
    [MetricSpace (VectorDomain (IntDomain Int)) M]
    [MetricSpace (VectorDomain (IntDomain Nat)) M]
    (domain : VectorDomain (IntDomain Nat)) (metric : M)
    (m : Measurement (VectorDomain (IntDomain Int)) M (List Int))
    (hm : m.inputDomain = ⟨{},none⟩)
    (hc : MetricSpace.compatible domain metric)
    (sound : ∀ (x y : List Nat) d, MetricSpace.close domain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric (x.map Int.ofNat) (y.map Int.ofNat) d) :
    Measurement (VectorDomain (IntDomain Nat)) M (List Nat) :=
  let f : Transformation (VectorDomain (IntDomain Nat)) M (VectorDomain (IntDomain Int)) M := {
    inputDomain := domain
    inputMetric := metric
    outputDomain := m.inputDomain
    outputMetric := m.inputMetric
    eval := List.map Int.ofNat
    map := id
    inputCompatible := hc
    outputCompatible := m.inputCompatible
    valid := by
      intro xs _
      rw [hm]
      exact ⟨True.intro,fun _ _ => ⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩
    stable x y d _ _ h := sound x y d h }
  (thenMeasurementCompatible f m rfl rfl).postprocess
    (List.map (unsignedRelease domain.elementDomain))

def makeNatVectorLaplace (domain : VectorDomain (IntDomain Nat)) (metric : L1Distance Nat)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Nat)) (L1Distance Nat) (List Nat) :=
  liftNatVectorNoise domain metric (makeRawVectorLaplace ⟨{},none⟩ metric num den hn hd)
    rfl True.intro (by
      intro x y d h
      change x.length = y.length ∧ _ at h
      change (x.map Int.ofNat).length = (y.map Int.ofNat).length ∧ _
      simpa only [List.length_map] using h)

def makeNatVectorLaplaceFloatDistance (domain : VectorDomain (IntDomain Nat))
    (metric : L1Distance Float) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Nat)) (L1Distance Float) (List Nat) :=
  (makeNatVectorLaplace domain .unit num den hn hd).withDistance metric integralFloatRadius
    True.intro (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)

def makeNatVectorGaussian (domain : VectorDomain (IntDomain Nat)) (metric : L2Distance Float)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain Nat)) (L2Distance Float) (List Nat) :=
  liftNatVectorNoise domain metric (makeRawVectorGaussian ⟨{},none⟩ metric num den hn hd)
    rfl True.intro (by
      intro x y d h
      change (match decodeFloat d with
        | none => d.toBits = 0x7ff0000000000000
        | some q => 0 ≤ q ∧ x.length = y.length ∧
            (coordinateDistance 2 (x.map Int.ofNat) (y.map Int.ofNat) : Rat) ≤ q*q) at h
      change (match decodeFloat d with
        | none => d.toBits = 0x7ff0000000000000
        | some q => 0 ≤ q ∧ (x.map Int.ofNat).length = (y.map Int.ofNat).length ∧
            (coordinateDistance 2 (x.map Int.ofNat) (y.map Int.ofNat) : Rat) ≤ q*q)
      simpa only [List.length_map] using h)

end OpenDP
