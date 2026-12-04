import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3126M : Machine 4 := unpackMachine4 1189581277
noncomputable def c3126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3126tll c3126tlr
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccffefffbcfec3f8cfecff8c3ec0cb03e3ff7cfd0ff73fdfff40fe
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3126t⟩
theorem c3126tll_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tll.values = true := by
  decide +kernel
theorem c3126tlr_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tlr.values = true := by
  decide +kernel
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3126tll c3126tlr (by decide +kernel) c3126tll_closed c3126tlr_closed
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 486381277
noncomputable def c3127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc30cccf033ff03030f0cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c3127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7ff1cfc4ff10cf4cf1f3c40f13f33fccc3c43f1
noncomputable def c3127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3127tll c3127tlr
noncomputable def c3127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c3ec3cb032cccb3f23ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c3127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc33ffbffef30ccfef3fbf3eccf8f3ec3fb3fe
noncomputable def c3127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3127trl c3127trr
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3127t⟩
theorem c3127tll_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tll.values = true := by
  decide +kernel
theorem c3127tlr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tlr.values = true := by
  decide +kernel
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3127tll c3127tlr (by decide +kernel) c3127tll_closed c3127tlr_closed
theorem c3127trl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127trl.values = true := by
  decide +kernel
theorem c3127trr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127trr.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3127trl c3127trr (by decide +kernel) c3127trl_closed c3127trr_closed
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 550381277
noncomputable def c3128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c3128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f13f33fcc03c73f1
noncomputable def c3128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3128tll c3128tlr
noncomputable def c3128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfb03e30f833e3ff7ffdf3f43fdcff7032
noncomputable def c3128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33ffbffe330fcfefcfb0fe33fb3fe
noncomputable def c3128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3128trl c3128trr
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3128t⟩
theorem c3128tll_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tll.values = true := by
  decide +kernel
theorem c3128tlr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tlr.values = true := by
  decide +kernel
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3128tll c3128tlr (by decide +kernel) c3128tll_closed c3128tlr_closed
theorem c3128trl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128trl.values = true := by
  decide +kernel
theorem c3128trr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128trr.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3128trl c3128trr (by decide +kernel) c3128trl_closed c3128trr_closed
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 1190381277
noncomputable def c3129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3129tll c3129tlr
noncomputable def c3129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb032c0f8ffdf3f43fdcff7ffd
noncomputable def c3129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cf3fe33fbcfe0ff8ffe
noncomputable def c3129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3129trl c3129trr
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3129t⟩
theorem c3129tll_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tll.values = true := by
  decide +kernel
theorem c3129tlr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tlr.values = true := by
  decide +kernel
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3129tll c3129tlr (by decide +kernel) c3129tll_closed c3129tlr_closed
theorem c3129trl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trl.values = true := by
  decide +kernel
theorem c3129trr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trr.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3129trl c3129trr (by decide +kernel) c3129trl_closed c3129trr_closed
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 1315341297
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1003c7c0f103fc4f0cc000c300303c0c3f0cc
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc0f833fefcffbc3fd0c3f730fd00ff4303e
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 2595501297
noncomputable def c3131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0405a800396cabea000e5b2b2600002812e5600006025da8000180000000006018530000180015600006025da807b944
noncomputable def c3131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a3dc5f24b596e31eb17d65b8c7ac7b596e31eb1930a000f2640028003dadacac0001236b260f71895000001ee25585c8003dad
noncomputable def c3131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16192129) c3131tll c3131tlr
noncomputable def c3131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x930a0000c08b59007b8f57d6401ee3d7b59007b8f57d640027b67b590009ed9976a3dc5f26b2e8003dd52d640027b664c2807b8e5
noncomputable def c3131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed64000edbfb57807bac62d64000183df59000060f000a01eeb18b57807bac66172000163ab2e8000aa6acba3dc6b19f57807bac6
noncomputable def c3131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3131trl c3131trr
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953477298121) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63dc40018000), (unpackWindows 15 3 5 0x1597585ccbb5abea02d7b593eb22d65dabdf5796afac9926140028000), c3131t⟩
theorem c3131tll_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tll.values = true := by
  decide +kernel
theorem c3131tlr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tlr.values = true := by
  decide +kernel
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16192129) c3131tll c3131tlr (by decide +kernel) c3131tll_closed c3131tlr_closed
theorem c3131trl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131trl.values = true := by
  decide +kernel
theorem c3131trr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131trr.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3131trl c3131trr (by decide +kernel) c3131trl_closed c3131trr_closed
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953477298121) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 2595661297
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c70031300c4f0cc000c0f030fc33300f1
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffbc00fccff8303e0cff8f3fe0c008c3fdf0ff403fd0c3f730fdc0ff73002
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 2595821297
noncomputable def c3133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1c03c70031003c4f0cc000c0f030fc3300ff1
noncomputable def c3133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3cffbf3fe0cff830020c0fb33fec000bc3fd0000b03fdcc3f403fd30ff4c002
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3133t⟩
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tl.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tr.values = true := by
  decide +kernel
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 2596461297
noncomputable def c3134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc70ff1f03c40ff1f3fc70031003c4f0cc000c0f030fc33300f1
noncomputable def c3134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fef003c33fe0c0fb303eccffb03fdf0ff730fdc00f430fd00ff43002
noncomputable def c3134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c3134tl c3134tr
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3134t⟩
theorem c3134tl_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134tl.values = true := by
  decide +kernel
theorem c3134tr_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134tr.values = true := by
  decide +kernel
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c3134tl c3134tr (by decide +kernel) c3134tl_closed c3134tr_closed
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 2596781297
noncomputable def c3135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc70ff1c03c40ff1f3fc40031c00c4f0cc000c0f030fc33000f1
noncomputable def c3135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003fc00fccffbf3fe0003c30020c0fb03fdcc3f403fdf0ff433fe
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3135t⟩
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tl.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tr.values = true := by
  decide +kernel
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 2597101297
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff13ffc700f103fc70ff1fc3330031000c0f0303c33000f1
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fef003c303e0cffb33fec0ff7c3fd0c3f730fd00ff43032
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 2597261297
noncomputable def c3137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff13ffc40ff1003c700f1c3fc700313c0c4f0cc000c0f030fc333f031
noncomputable def c3137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833feccffbc3fd0c0c803fd0c3f730fdc0ff7f032
noncomputable def c3137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3137tl c3137tr
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3137t⟩
theorem c3137tl_closed : every (GhostNGram.checkLocal c3137M c3137S 2) c3137tl.values = true := by
  decide +kernel
theorem c3137tr_closed : every (GhostNGram.checkLocal c3137M c3137S 2) c3137tr.values = true := by
  decide +kernel
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 2) c3137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3137tl c3137tr (by decide +kernel) c3137tl_closed c3137tr_closed
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 2597421297
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff103fc70ff1f3fc70031003c4f0cc000c0f030fc33300f1
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833feccff830323c0cb03fdcc3f403fdf0ff7f032
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 2597901297
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff1f3fc700f1c00c400f103fc4f0ccfc33000cc000c0f030c03300031
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff003f33fe0c0f833fefcffb03fdf0ff730fdfffc430fd00ff43032
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 2598381297
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff1000f7cff103fc70ff13ffc70031003c4f0cc000c0f030fc33300f1
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfccffbf3fef003c30320c0fb03fdcc3f403fdf0ff433fe
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 3875501297
noncomputable def c3141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc40ff1c3fc7cff1fc33000f1000c0f0303c33300f1
noncomputable def c3141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c33feccffbf3fef0ff70002cc3f403fdc0ff4303e
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3141t⟩
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tl.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tr.values = true := by
  decide +kernel
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 3875661297
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c40031300c4f0cc000c0f030fc33300f1
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3cffbf3fe0cffb30020c0fb33fec0008c3fdf0ff403fd0c3f730fdc0ff43002
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 3875821297
noncomputable def c3143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc40ff1c3fc7cff1fc33000f1000c0f0303c33300f1
noncomputable def c3143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fef003c303e0cffb33fef0ff40002cc3f403fdc0ff70002
noncomputable def c3143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3143tl c3143tr
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3143t⟩
theorem c3143tl_closed : every (GhostNGram.checkLocal c3143M c3143S 2) c3143tl.values = true := by
  decide +kernel
theorem c3143tr_closed : every (GhostNGram.checkLocal c3143M c3143S 2) c3143tr.values = true := by
  decide +kernel
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 2) c3143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3143tl c3143tr (by decide +kernel) c3143tl_closed c3143tr_closed
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 3876621297
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef003cf002c000bc0020c0f80ff10c3f4f0cc000c0f030003c403fd
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 3877261297
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc70ff1c03c40ff1f3fc43031fc0c4f0cc000c0f030fc33000f1
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833feccffb00323c0cb03fdcc3f403fdf0ff7f032
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 3877421297
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc430fdc3fc7cff13ffc400f1c03c4f0cc000c0f030fc3300ff1
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833feccff830323c0cbc3fd00ff703fdc00cbf032
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 3878061297
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1f03c40ff13ffc7f0cc000c0f0303c33000f1
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc0f833fefcffb0032cc3f403fdf0ff4303e
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 7715341297
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c03fd0c0f833fe003c40ff1000c0f0303c33030fd
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 2) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 8995661297
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc40ff1fc0c400f10ffc4c031f00c4f0cc000c0f030fc330f031
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833fe3cffbc3fdcc00803fd0c3f730fd30ff7f002
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 8995821297
noncomputable def c3150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc70ff1c03c40ff1f3fc4f031fc0c4f0cc000c0f030fc33000f1
noncomputable def c3150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fef003c33fefc008303eccff80002c000b03fdcc3f403fdf0ff7c002
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3150t⟩
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tl.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tr.values = true := by
  decide +kernel
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 8996461297
noncomputable def c3151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef003ff0020c3f403fd0c0f800f103fc4f0cc000c0f0303c0c4f03d
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3151t⟩
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151t.values = true := by
  decide +kernel
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 8996621297
noncomputable def c3152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffccfffc0f0cc3cf33f0f0000c0f030fc0c3f3f0
noncomputable def c3152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff4f0fd00ff40ff13ccc4ff31003c430fd
noncomputable def c3152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c3152tll c3152tlr
noncomputable def c3152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbf3c2fff0bf00203ff43ffd3fff7f0c2
noncomputable def c3152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fc0cff0f3c3ffe3ccf8ff3e0cffbc00f
noncomputable def c3152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3152trl c3152trr
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3152t⟩
theorem c3152tll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tll.values = true := by
  decide +kernel
theorem c3152tlr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlr.values = true := by
  decide +kernel
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c3152tll c3152tlr (by decide +kernel) c3152tll_closed c3152tlr_closed
theorem c3152trl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trl.values = true := by
  decide +kernel
theorem c3152trr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trr.values = true := by
  decide +kernel
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3152trl c3152trr (by decide +kernel) c3152trl_closed c3152trr_closed
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 8997101297
noncomputable def c3153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162dab5d7000000032810162000dd722bcb6ad754caf2dab5d500588ead75c8af23ab5d522bc8003754caf2000dd522bc8000180000000006000538000180caf200006032bc8ead754
noncomputable def c3153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22bc80085b9caf200216e72bcd5b56ad016356d5ab62bcd5b56ad016200216e405880756ad8af201d5ab400055b76950000dbb4a040000077695000a000ee772bc80756ad
noncomputable def c3153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15651457) c3153tll c3153tlr
noncomputable def c3153trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e56dab6b94002800038e5e563ab6b957958003ae52c563ab6b94b15b6adae5000adab6f172bcb6b25b9000a3ab6f14058b6b25b98af23ac96e72bc8eb25b98af2dac96e4b158003ae5
noncomputable def c3153trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1755b59375e5d56d64dcb1700759372c5c000103d797000040f5e5c01d64dd7958075cca2c5756d7328002d5b78b65e56000328800280778b62c5601d7329795d5b5cca
noncomputable def c3153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761685609634) c3153trl c3153trr
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23771948473) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab6e01deada80756d5a3ab40018000), (unpackWindows 7 3 5 0x195e62bc80b15e5658ac0028000), c3153t⟩
theorem c3153tll_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tll.values = true := by
  decide +kernel
theorem c3153tlr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tlr.values = true := by
  decide +kernel
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15651457) c3153tll c3153tlr (by decide +kernel) c3153tll_closed c3153tlr_closed
theorem c3153trl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153trl.values = true := by
  decide +kernel
theorem c3153trr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153trr.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761685609634) c3153trl c3153trr (by decide +kernel) c3153trl_closed c3153trr_closed
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23771948473) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 8997261297
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef003ff0320c3f403fd0c0fbf031003c4f0cc000c0f0303c0c40ff1
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 8997421297
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef003ff0320c3f403fd0c0fbf031003c4f0cc000c0f0303c0c40ff1
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 8997901297
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbc00f00ff7f0320c0f800f103fc4f0cc000c0f0303c0c430fd
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 8998061297
noncomputable def c3157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd0c3f400f103fc4f0fd3ccc4ffcc3c0c4f0cc000c0f0303cf30ff31
noncomputable def c3157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003c33fe0fffbc0cffffcbf0f2fcfc8fffd03ff43ffdfc0c8303e
noncomputable def c3157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3157tl c3157tr
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3157t⟩
theorem c3157tl_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157tl.values = true := by
  decide +kernel
theorem c3157tr_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157tr.values = true := by
  decide +kernel
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3157tl c3157tr (by decide +kernel) c3157tl_closed c3157tr_closed
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 10275501297
noncomputable def c3158tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a755db7cc82c540003282a750077cc82c5401df32235380001800000000060005380001803d4e0000602a750000ca0
noncomputable def c3158tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d4edbb5d700588eed75c3d4edbb5d70f538eed75c3d4e000dd72353800375c0162000dd723538eed75c
noncomputable def c3158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761649659080) c3158tlll c3158tllr
noncomputable def c3158tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c6a000ee740028003b9da9ea000ee7400000776950000000ca040000eed2810000dbb4a040005db7695
noncomputable def c3158tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d4e3be6aa40588019aa93d4e3be6aa4f538019aa92c6a3bb6e76a7ab6edb9d2c6adbb6e763538019aa9
noncomputable def c3158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2919117020061) c3158tlrl c3158tlrr
noncomputable def c3158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23814133596) c3158tll c3158tlr
noncomputable def c3158trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16201ddb54f5380776d58d4e01ddb540028eedbc53d4edbe6aa6353b6f9aa90162dbe6aa4002b6edbc5
noncomputable def c3158trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16200214e8f53800853a8d4e00214e800280778b68d4f76ddb54058ddb76d5000a0000e38002ddb78b6
noncomputable def c3158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053304780501) c3158trll c3158trlr
noncomputable def c3158trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa9ea01dcf9aa7a80003e62c6a0000f9a353b6f253a8d4e3bc94e80588ef253a3d4edbc94e8058b6f253a
noncomputable def c3158trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5d76de4dcb170077937a9dd76de4dcb17000040fa9eb76dcf98b1addb73e6a9dc000103ea770077937
noncomputable def c3158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763028272102) c3158trrl c3158trrr
noncomputable def c3158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053222184250) c3158trl c3158trr
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23772240553) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb80776dda3bb40018000), (unpackWindows 7 3 5 0x58d6a7a80b18d4e7a9c0028000), c3158t⟩
theorem c3158tlll_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tlll.values = true := by
  decide +kernel
theorem c3158tllr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tllr.values = true := by
  decide +kernel
theorem c3158tll_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761649659080) c3158tlll c3158tllr (by decide +kernel) c3158tlll_closed c3158tllr_closed
theorem c3158tlrl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tlrl.values = true := by
  decide +kernel
theorem c3158tlrr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tlrr.values = true := by
  decide +kernel
theorem c3158tlr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2919117020061) c3158tlrl c3158tlrr (by decide +kernel) c3158tlrl_closed c3158tlrr_closed
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23814133596) c3158tll c3158tlr (by decide +kernel) c3158tll_closed c3158tlr_closed
theorem c3158trll_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trll.values = true := by
  decide +kernel
theorem c3158trlr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trlr.values = true := by
  decide +kernel
theorem c3158trl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053304780501) c3158trll c3158trlr (by decide +kernel) c3158trll_closed c3158trlr_closed
theorem c3158trrl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trrl.values = true := by
  decide +kernel
theorem c3158trrr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trrr.values = true := by
  decide +kernel
theorem c3158trr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763028272102) c3158trrl c3158trrr (by decide +kernel) c3158trrl_closed c3158trrr_closed
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053222184250) c3158trl c3158trr (by decide +kernel) c3158trl_closed c3158trr_closed
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23772240553) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 10275661297
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff103fc43ff1cffc4c031f00c4f0cc000c0f030fc33000f1
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833fe3cffb30023c008c3fdcc3f403fdf0ff7f002
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 10275821297
noncomputable def c3160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f4fff1c3fc7cff1fffc400f1c03c4f0cc000c0f030fc3300ff1
noncomputable def c3160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00f0c0f833feccffbc0023c0080002c0ff7c3fdc000bf002
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3160t⟩
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tl.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tr.values = true := by
  decide +kernel
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 10276621297
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fef003c03fd3c008303e003c40ff1000c0f0303c33030fd
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 10277101297
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f403fd03fc4ffcc003c430fd3c333f3f0fffc3f030000c0f030fc3c0f3cc
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003c33fe0fffbc0cf3fcc8f0323ccc83ffd3cff40ffd3fff4303e
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 10277261297
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef003ff03200ff4f0320c0f800f103fc4f0cc000c0f030fc0c430fd
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 2) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 10277421297
noncomputable def c3164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbc00f3c0cbf0320c0f80ff10c3f4f0cc000c0f030003c403fd
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3164t⟩
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 2) c3164t.values = true := by
  decide +kernel
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 10278061297
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fef003c03fd3c0c8303e003c40ff1000c0f0303c33030fd
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 2) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 10278381297
noncomputable def c3166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003c30cf00cf8f0320c0f833fe0c3f400f103fc430f0000c0f0303c33003fd
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3166t⟩
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 2) c3166t.values = true := by
  decide +kernel
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 12067341297
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003f003c03fd0c0f833fe003c40ff1000c0f0303c33030fd
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 15395501297
noncomputable def c3168tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ab6a000e13005a800386cac160000a04b94800018000000000601653000018001520000602ada8f6f83c
noncomputable def c3168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16af7f5b04b586defead6d61b7bfab40028003da5ac163dbde54000007b79582ca000f26565c8003da5
noncomputable def c3168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16183937) c3168tll c3168tlr
noncomputable def c3168trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123ab0b80039ed82ca0000c09b580073edd016a39f5b06ada8e7d6c12d6001cfb760b2807b7e5
noncomputable def c3168trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d6001eeefcb58000058f6d60000163cb568073af6000a01eeaf8b56edefaf66d5bb7bebd9b568073af6
noncomputable def c3168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1536658769038) c3168trl c3168trr
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944936171201) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d80731edfb7bc0018000), (unpackWindows 11 3 5 0xb2e6ada80b56d605ac1b5696adac1705940028000), c3168t⟩
theorem c3168tll_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tll.values = true := by
  decide +kernel
theorem c3168tlr_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tlr.values = true := by
  decide +kernel
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16183937) c3168tll c3168tlr (by decide +kernel) c3168tll_closed c3168tlr_closed
theorem c3168trl_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168trl.values = true := by
  decide +kernel
theorem c3168trr_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168trr.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1536658769038) c3168trl c3168trr (by decide +kernel) c3168trl_closed c3168trr_closed
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944936171201) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 15395661297
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff1003c40ff10ffc4c031f00c4f0cc000c0f030fc3333031
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc03f0c0f833fe3cffbc3fdcc00803fd0c3f730fd30ff4f002
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 15395821297
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff10c3f7cff103fc70ff13ffc73031003c4f0cc000c0f030fc33300f1
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc03f0c0f833feccffb0002f000bc3fd00ff703fd00008f002
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 15396621297
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1003c40ff13ffc7f0cc000c0f0303c3333031
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03fcc0f833fefcff8f002cc3f403fdf0ff4303e
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 15396781297
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc430fd003c40ff13ffc730313c0c4f0cc000c0f030fc333f031
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03ff00fc303fcc0fc303e0cff8f00200ff7c3fdfc00bf3fe
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 2) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 2) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 2) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 15397261297
noncomputable def c3173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc400f103fc4fff1fc3333031000c0f0303c333f031
noncomputable def c3173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c0f833fefcff8f032cc3f403fdf0ff7f032
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3173t⟩
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173tl.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173tr.values = true := by
  decide +kernel
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 2) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 15397421297
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1003c40ff13ffc7f0cc000c0f0303c3333031
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c0f833fefcff8f032cc3f403fdf0ff7f032
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 2) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 2) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 2) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 15397901297
noncomputable def c3175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff1003c40ff10ffc4f0ccfc33030cc000c0f030cc3333031
noncomputable def c3175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0cff8f3fefcffbc3fd3c0c803fd0c3f730fd30ff4303e
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3175t⟩
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tl.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tr.values = true := by
  decide +kernel
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 15398061297
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1003c40ff13ffc7f0cc000c0f0303c3333031
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc33fefcff8f032cc3f403fdf0ff4303e
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 15398381297
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f40ff13ffc7fff1fc3333031000c0f0303c33000f1
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fff3fef00fc30ff3c0c8303ecc3f403fdf0ff433fe
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 16675501297
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819b6601e60f005980038649b66000e1921548000180000000006020b30000180015200006017748000180
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16797edb04b380f2fdad6ce03cbf6b670a8003ca5000001e5e567058003b99000a000f2960bb8003ca5
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15921793) c3178tll c3178tlr
noncomputable def c3178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c2a000123a7058000302000a0001239b380079dd501663cedb066d98f3b6c12ce001e775670580797dd
noncomputable def c3178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ce0000eb9cb38000058f6ce0000163cb3680799ee000a01e66f8b368f2f9ee6cda3cbe7b9b3680799ee
noncomputable def c3178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249354904718) c3178trl c3178trr
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669831763649) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cbc0018000), (unpackWindows 11 3 5 0x105de70acdb30166d9c0b38366d2cdb382c0028000), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15921793) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178trl_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178trl.values = true := by
  decide +kernel
theorem c3178trr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178trr.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249354904718) c3178trl c3178trr (by decide +kernel) c3178trl_closed c3178trr_closed
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669831763649) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 16675661297
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc40ff10ffc73ff1fc330c031000c0f0303c33000f1
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc33fe3cffbf3fef0ff73002cc3f403fd30ff4303e
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 16675821297
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3ffc7fff10ffc4cff1f3fc73ff103fc400f1c03c4f0cc000c0f030fc3330ff1
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffbc03fccff8303e0cff8f3fe300080002c0008c3fd00ff703fdf0ff73002
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 16676781297
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fef00fc03fdcc008303e003c40ff1000c0f0303c33030fd
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 16677101297
noncomputable def c3182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc40ff13ffc7f0cc000c0f0303c33000f1
noncomputable def c3182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc33fefcffb3032cc3f403fdf0ff4303e
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3182t⟩
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 2) c3182tl.values = true := by
  decide +kernel
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 2) c3182tr.values = true := by
  decide +kernel
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 2) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 16677261297
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc400f103fc4fff1fc330f031000c0f0303c333f031
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c0f833fefcffb3032cc3f403fdf0ff7f032
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 16677421297
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03fc4fff1fffc7f0cc000c0f0303c33000f1
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c0f833fefcff8f03200ff7c3fdcc0cbf032
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 16677901297
noncomputable def c3185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1c3fc700f103fc7cff1fc333c0cc3c33000cc000c0f030c033000f1
noncomputable def c3185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003ff00fff3fe0cffb33fe000fc3032cc0cb03fdcc3f403fdf0ff4303e
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3185t⟩
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tl.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tr.values = true := by
  decide +kernel
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 16678381297
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03fc4fff1fffc7f0cc000c0f0303c33000f1
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff0cffbf3fef00fc303e00ff7c3fdcc0cb303e
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
