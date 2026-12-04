import SchneewolfMath.BusyBeaver.BB4.Part103Tree009
import SchneewolfMath.BusyBeaver.BB4.Part103Tree010
import SchneewolfMath.BusyBeaver.BB4.Part103Tree011
import SchneewolfMath.BusyBeaver.BB4.Part103Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part103
noncomputable def p2448 : PartialMachine 4 := unpackPartial4 20533377
noncomputable def d2448 : SubtreeDB4 := (.node 21633595869 ⟨2,4,false,p2521,b2521⟩ (.node 12628153164 ⟨2,4,false,p2485,b2485⟩ (.node 7224887541 ⟨2,4,false,p2451,b2451⟩ (.node 5423799000 ⟨2,4,false,p2450,b2450⟩ (.node 3622710459 ⟨2,4,false,p2449,b2449⟩ .empty .empty) .empty) (.node 9025976082 ⟨2,4,false,p2468,b2468⟩ .empty .empty)) (.node 16230330246 ⟨2,4,false,p2487,b2487⟩ (.node 14429241705 ⟨2,4,false,p2486,b2486⟩ .empty .empty) (.node 18031418787 ⟨2,4,false,p2504,b2504⟩ .empty .empty))) (.node 30639038574 ⟨2,4,false,p2557,b2557⟩ (.node 25235772951 ⟨2,4,false,p2523,b2523⟩ (.node 23434684410 ⟨2,4,false,p2522,b2522⟩ .empty .empty) (.node 27036861492 ⟨2,4,false,p2540,b2540⟩ .empty .empty)) (.node 34241215656 ⟨2,4,false,p2559,b2559⟩ (.node 32440127115 ⟨2,4,false,p2558,b2558⟩ .empty .empty) (.node 36042304197 ⟨2,4,false,p2576,b2576⟩ .empty .empty))))
theorem b2448 : SubtreeBound4 3 4 false p2448 :=
  checkPartition4_sound d2448 _ _ _ _ (by decide +kernel)
noncomputable def p2595 : PartialMachine 4 := unpackPartial4 36869781
noncomputable def d2595 : SubtreeDB4 := (.node 39203553 ⟨2,3,false,p2636,b2636⟩ (.node 38231148 ⟨2,3,false,p2616,b2616⟩ (.node 37647705 ⟨2,3,false,p2598,b2598⟩ (.node 37453224 ⟨2,3,false,p2597,b2597⟩ (.node 37258743 ⟨2,3,false,p2596,b2596⟩ .empty .empty) .empty) (.node 37842186 ⟨2,4,false,p2599,b2599⟩ .empty .empty)) (.node 38620110 ⟨2,3,false,p2618,b2618⟩ (.node 38425629 ⟨2,3,false,p2617,b2617⟩ .empty .empty) (.node 38814591 ⟨2,4,false,p2619,b2619⟩ .empty .empty))) (.node 40175958 ⟨2,3,false,p2656,b2656⟩ (.node 39592515 ⟨2,3,false,p2638,b2638⟩ (.node 39398034 ⟨2,3,false,p2637,b2637⟩ .empty .empty) (.node 39786996 ⟨2,4,false,p2639,b2639⟩ .empty .empty)) (.node 40564920 ⟨2,3,false,p2658,b2658⟩ (.node 40370439 ⟨2,3,false,p2657,b2657⟩ .empty .empty) (.node 40759401 ⟨2,4,false,p2659,b2659⟩ .empty .empty))))
theorem b2595 : SubtreeBound4 3 3 false p2595 :=
  checkPartition4_sound d2595 _ _ _ _ (by decide +kernel)
noncomputable def p2676 : PartialMachine 4 := unpackPartial4 40953882
noncomputable def d2676 : SubtreeDB4 := (.node 1070147334 ⟨2,4,false,p2733,b2733⟩ (.node 641316729 ⟨2,4,false,p2713,b2713⟩ (.node 384018366 ⟨2,4,false,p2679,b2679⟩ (.node 298252245 ⟨2,4,false,p2678,b2678⟩ (.node 212486124 ⟨2,4,false,p2677,b2677⟩ .empty .empty) .empty) (.node 469784487 ⟨2,4,false,p2696,b2696⟩ .empty .empty)) (.node 812848971 ⟨2,4,false,p2715,b2715⟩ (.node 727082850 ⟨2,4,false,p2714,b2714⟩ .empty .empty) (.node 898615092 ⟨2,4,false,p2732,b2732⟩ .empty .empty))) (.node 1498977939 ⟨2,4,false,p2769,b2769⟩ (.node 1241679576 ⟨2,4,false,p2735,b2735⟩ (.node 1155913455 ⟨2,4,false,p2734,b2734⟩ .empty .empty) (.node 1327445697 ⟨2,4,false,p2752,b2752⟩ .empty .empty)) (.node 1670510181 ⟨2,4,false,p2771,b2771⟩ (.node 1584744060 ⟨2,4,false,p2770,b2770⟩ .empty .empty) (.node 1756276302 ⟨2,4,false,p2788,b2788⟩ .empty .empty))))
theorem b2676 : SubtreeBound4 3 4 false p2676 :=
  checkPartition4_sound d2676 _ _ _ _ (by decide +kernel)
noncomputable def p2791 : PartialMachine 4 := unpackPartial4 57290286
noncomputable def d2791 : SubtreeDB4 := (.node 59624058 ⟨2,3,false,p2832,b2832⟩ (.node 58651653 ⟨2,3,false,p2812,b2812⟩ (.node 58068210 ⟨2,3,false,p2794,b2794⟩ (.node 57873729 ⟨2,3,false,p2793,b2793⟩ (.node 57679248 ⟨2,3,false,p2792,b2792⟩ .empty .empty) .empty) (.node 58262691 ⟨2,4,false,p2795,b2795⟩ .empty .empty)) (.node 59040615 ⟨2,3,false,p2814,b2814⟩ (.node 58846134 ⟨2,3,false,p2813,b2813⟩ .empty .empty) (.node 59235096 ⟨2,4,false,p2815,b2815⟩ .empty .empty))) (.node 60596463 ⟨2,3,false,p2852,b2852⟩ (.node 60013020 ⟨2,3,false,p2834,b2834⟩ (.node 59818539 ⟨2,3,false,p2833,b2833⟩ .empty .empty) (.node 60207501 ⟨2,4,false,p2835,b2835⟩ .empty .empty)) (.node 60985425 ⟨2,3,false,p2854,b2854⟩ (.node 60790944 ⟨2,3,false,p2853,b2853⟩ .empty .empty) (.node 61179906 ⟨2,4,false,p2855,b2855⟩ .empty .empty))))
theorem b2791 : SubtreeBound4 3 3 false p2791 :=
  checkPartition4_sound d2791 _ _ _ _ (by decide +kernel)
noncomputable def p2872 : PartialMachine 4 := unpackPartial4 61374387
noncomputable def d2872 : SubtreeDB4 := (.node 21674436879 ⟨2,4,false,p2961,b2961⟩ (.node 12668994174 ⟨2,4,false,p2909,b2909⟩ (.node 7265728551 ⟨2,4,false,p2875,b2875⟩ (.node 5464640010 ⟨2,4,false,p2874,b2874⟩ (.node 3663551469 ⟨2,4,false,p2873,b2873⟩ .empty .empty) .empty) (.node 9066817092 ⟨2,4,false,p2892,b2892⟩ .empty .empty)) (.node 16271171256 ⟨2,4,false,p2927,b2927⟩ (.node 14470082715 ⟨2,4,false,p2926,b2926⟩ .empty .empty) (.node 18072259797 ⟨2,4,false,p2944,b2944⟩ .empty .empty))) (.node 30679879584 ⟨2,4,false,p2997,b2997⟩ (.node 25276613961 ⟨2,4,false,p2963,b2963⟩ (.node 23475525420 ⟨2,4,false,p2962,b2962⟩ .empty .empty) (.node 27077702502 ⟨2,4,false,p2980,b2980⟩ .empty .empty)) (.node 34282056666 ⟨2,4,false,p3015,b3015⟩ (.node 32480968125 ⟨2,4,false,p3014,b3014⟩ .empty .empty) (.node 36083145207 ⟨2,4,false,p3016,b3016⟩ .empty .empty))))
theorem b2872 : SubtreeBound4 3 4 false p2872 :=
  checkPartition4_sound d2872 _ _ _ _ (by decide +kernel)
noncomputable def p3035 : PartialMachine 4 := unpackPartial4 77710791
noncomputable def d3035 : SubtreeDB4 := (.node 80044563 ⟨2,3,false,p3076,b3076⟩ (.node 79072158 ⟨2,3,false,p3056,b3056⟩ (.node 78488715 ⟨2,3,false,p3038,b3038⟩ (.node 78294234 ⟨2,3,false,p3037,b3037⟩ (.node 78099753 ⟨2,3,false,p3036,b3036⟩ .empty .empty) .empty) (.node 78683196 ⟨2,4,false,p3039,b3039⟩ .empty .empty)) (.node 79461120 ⟨2,3,false,p3058,b3058⟩ (.node 79266639 ⟨2,3,false,p3057,b3057⟩ .empty .empty) (.node 79655601 ⟨2,4,false,p3059,b3059⟩ .empty .empty))) (.node 81016968 ⟨2,3,false,p3096,b3096⟩ (.node 80433525 ⟨2,3,false,p3078,b3078⟩ (.node 80239044 ⟨2,3,false,p3077,b3077⟩ .empty .empty) (.node 80628006 ⟨2,4,false,p3079,b3079⟩ .empty .empty)) (.node 81405930 ⟨2,3,false,p3098,b3098⟩ (.node 81211449 ⟨2,3,false,p3097,b3097⟩ .empty .empty) (.node 81600411 ⟨2,4,false,p3099,b3099⟩ .empty .empty))))
theorem b3035 : SubtreeBound4 3 3 false p3035 :=
  checkPartition4_sound d3035 _ _ _ _ (by decide +kernel)
noncomputable def p3116 : PartialMachine 4 := unpackPartial4 81794892
noncomputable def d3116 : SubtreeDB4 := (.node 1110988344 ⟨2,4,false,p3173,b3173⟩ (.node 682157739 ⟨2,4,false,p3153,b3153⟩ (.node 424859376 ⟨2,4,false,p3135,b3135⟩ (.node 339093255 ⟨2,4,false,p3134,b3134⟩ (.node 253327134 ⟨2,4,false,p3117,b3117⟩ .empty .empty) .empty) (.node 510625497 ⟨2,4,false,p3136,b3136⟩ .empty .empty)) (.node 853689981 ⟨2,4,false,p3155,b3155⟩ (.node 767923860 ⟨2,4,false,p3154,b3154⟩ .empty .empty) (.node 939456102 ⟨2,4,false,p3172,b3172⟩ .empty .empty))) (.node 1539818949 ⟨2,4,false,p3225,b3225⟩ (.node 1282520586 ⟨2,4,false,p3191,b3191⟩ (.node 1196754465 ⟨2,4,false,p3174,b3174⟩ .empty .empty) (.node 1368286707 ⟨2,4,false,p3208,b3208⟩ .empty .empty)) (.node 1711351191 ⟨2,4,false,p3227,b3227⟩ (.node 1625585070 ⟨2,4,false,p3226,b3226⟩ .empty .empty) (.node 1797117312 ⟨2,4,false,p3244,b3244⟩ .empty .empty))))
theorem b3116 : SubtreeBound4 3 4 false p3116 :=
  checkPartition4_sound d3116 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part103
