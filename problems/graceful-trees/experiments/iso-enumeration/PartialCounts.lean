import SchneewolfMath.Graceful.CanonicalStages.Data1
import SchneewolfMath.Graceful.CanonicalStages.N1Step0
import SchneewolfMath.Graceful.CanonicalStages.Data2
import SchneewolfMath.Graceful.CanonicalStages.N2Step0
import SchneewolfMath.Graceful.CanonicalStages.Data3
import SchneewolfMath.Graceful.CanonicalStages.N3Step0
import SchneewolfMath.Graceful.CanonicalStages.Data4
import SchneewolfMath.Graceful.CanonicalStages.N4Step0
import SchneewolfMath.Graceful.CanonicalStages.N4Step1
import SchneewolfMath.Graceful.CanonicalStages.Data5
import SchneewolfMath.Graceful.CanonicalStages.N5Step0
import SchneewolfMath.Graceful.CanonicalStages.N5Step1
import SchneewolfMath.Graceful.CanonicalStages.N5Step2
import SchneewolfMath.Graceful.CanonicalStages.Data6
import SchneewolfMath.Graceful.CanonicalStages.N6Step0
import SchneewolfMath.Graceful.CanonicalStages.N6Step1
import SchneewolfMath.Graceful.CanonicalStages.N6Step2
import SchneewolfMath.Graceful.CanonicalStages.N6Step3
import SchneewolfMath.Graceful.CanonicalStages.N6Step4
import SchneewolfMath.Graceful.CanonicalStages.N6Step5

namespace SchneewolfMath.Graceful

theorem canonical_count_1 : (canonicalArrays 1).length = 1 := by
  rw [canonicalArrays, stage1_start]
  have hlen : stage1_0.length = 1 := by decide +kernel
  rw [hlen, stage1_0_step]
  rfl

theorem canonical_count_2 : (canonicalArrays 2).length = 1 := by
  rw [canonicalArrays, stage2_start]
  have hlen : stage2_0.length = 1 := by decide +kernel
  rw [hlen, stage2_0_step]
  rfl

theorem canonical_count_3 : (canonicalArrays 3).length = 1 := by
  rw [canonicalArrays, stage3_start]
  have hlen : stage3_0.length = 2 := by decide +kernel
  rw [hlen, stage3_0_step]
  rfl

theorem canonical_count_4 : (canonicalArrays 4).length = 2 := by
  rw [canonicalArrays, stage4_start]
  have hlen : stage4_0.length = 6 := by decide +kernel
  rw [hlen, stage4_0_step, stage4_1_step]
  rfl

theorem canonical_count_5 : (canonicalArrays 5).length = 3 := by
  rw [canonicalArrays, stage5_start]
  have hlen : stage5_0.length = 24 := by decide +kernel
  rw [hlen, stage5_0_step, stage5_1_step, stage5_2_step]
  rfl

theorem canonical_count_6 : (canonicalArrays 6).length = 6 := by
  rw [canonicalArrays, stage6_start]
  have hlen : stage6_0.length = 120 := by decide +kernel
  rw [hlen, stage6_0_step, stage6_1_step, stage6_2_step, stage6_3_step, stage6_4_step, stage6_5_step]
  rfl


#print axioms canonical_count_6
end SchneewolfMath.Graceful
