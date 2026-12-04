import SchneewolfMath.BusyBeaver.BB4.Part078Tree029
import SchneewolfMath.BusyBeaver.BB4.Part078Tree030
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def p7322 : PartialMachine 4 := unpackPartial4 23498564174
noncomputable def d7322 : SubtreeDB4 := (.node 23498675306 ⟨2,4,false,p7411,b7411⟩ (.node 23498629001 ⟨2,4,false,p7359,b7359⟩ (.node 23498601218 ⟨2,4,false,p7341,b7341⟩ (.node 23498591957 ⟨2,4,false,p7340,b7340⟩ (.node 23498582696 ⟨2,4,false,p7323,b7323⟩ .empty .empty) .empty) (.node 23498610479 ⟨2,4,false,p7342,b7342⟩ .empty .empty)) (.node 23498647523 ⟨2,4,false,p7377,b7377⟩ (.node 23498638262 ⟨2,4,false,p7376,b7376⟩ .empty .empty) (.node 23498656784 ⟨2,4,false,p7394,b7394⟩ .empty .empty))) (.node 23498721611 ⟨2,4,false,p7431,b7431⟩ (.node 23498693828 ⟨2,4,false,p7413,b7413⟩ (.node 23498684567 ⟨2,4,false,p7412,b7412⟩ .empty .empty) (.node 23498703089 ⟨2,4,false,p7414,b7414⟩ .empty .empty)) (.node 23498740133 ⟨2,4,false,p7449,b7449⟩ (.node 23498730872 ⟨2,4,false,p7448,b7448⟩ .empty .empty) (.node 23498749394 ⟨2,4,false,p7466,b7466⟩ .empty .empty))))
theorem b7322 : SubtreeBound4 3 4 false p7322 :=
  checkPartition4_sound d7322 _ _ _ _ (by decide +kernel)
noncomputable def p7468 : PartialMachine 4 := unpackPartial4 27100741256
noncomputable def d7468 : SubtreeDB4 := (.node 28129934708 ⟨2,4,false,p7509,b7509⟩ (.node 27701104103 ⟨2,4,false,p7473,b7473⟩ (.node 27443805740 ⟨2,4,false,p7471,b7471⟩ (.node 27358039619 ⟨2,4,false,p7470,b7470⟩ (.node 27272273498 ⟨2,4,false,p7469,b7469⟩ .empty .empty) .empty) (.node 27529571861 ⟨2,4,false,p7472,b7472⟩ .empty .empty)) (.node 27872636345 ⟨2,4,false,p7507,b7507⟩ (.node 27786870224 ⟨2,4,false,p7490,b7490⟩ .empty .empty) (.node 27958402466 ⟨2,4,false,p7508,b7508⟩ .empty .empty))) (.node 28558765313 ⟨2,4,false,p7529,b7529⟩ (.node 28301466950 ⟨2,4,false,p7527,b7527⟩ (.node 28215700829 ⟨2,4,false,p7526,b7526⟩ .empty .empty) (.node 28387233071 ⟨2,4,false,p7528,b7528⟩ .empty .empty)) (.node 28730297555 ⟨2,4,false,p7563,b7563⟩ (.node 28644531434 ⟨2,4,false,p7546,b7546⟩ .empty .empty) (.node 28816063676 ⟨2,4,false,p7564,b7564⟩ .empty .empty))))
theorem b7468 : SubtreeBound4 3 4 false p7468 :=
  checkPartition4_sound d7468 _ _ _ _ (by decide +kernel)
noncomputable def p7568 : PartialMachine 4 := unpackPartial4 36106183961
noncomputable def d7568 : SubtreeDB4 := (.node 37135377413 ⟨2,4,false,p7609,b7609⟩ (.node 36706546808 ⟨2,4,false,p7605,b7605⟩ (.node 36449248445 ⟨2,4,false,p7603,b7603⟩ (.node 36363482324 ⟨2,4,false,p7586,b7586⟩ (.node 36277716203 ⟨2,4,false,p7569,b7569⟩ .empty .empty) .empty) (.node 36535014566 ⟨2,4,false,p7604,b7604⟩ .empty .empty)) (.node 36878079050 ⟨2,4,false,p7607,b7607⟩ (.node 36792312929 ⟨2,4,false,p7606,b7606⟩ .empty .empty) (.node 36963845171 ⟨2,4,false,p7608,b7608⟩ .empty .empty))) (.node 37564208018 ⟨2,4,false,p7645,b7645⟩ (.node 37306909655 ⟨2,4,false,p7643,b7643⟩ (.node 37221143534 ⟨2,4,false,p7626,b7626⟩ .empty .empty) (.node 37392675776 ⟨2,4,false,p7644,b7644⟩ .empty .empty)) (.node 37735740260 ⟨2,4,false,p7647,b7647⟩ (.node 37649974139 ⟨2,4,false,p7646,b7646⟩ .empty .empty) (.node 37821506381 ⟨2,4,false,p7648,b7648⟩ .empty .empty))))
theorem b7568 : SubtreeBound4 3 4 false p7568 :=
  checkPartition4_sound d7568 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part078
