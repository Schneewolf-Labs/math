import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def c378M : Machine 4 := unpackMachine4 821508467
noncomputable def c378tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0303f300003003c00000003000fc003fc00
noncomputable def c378tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33000ccf0333f00ccc300f0c0fc303fc0c
noncomputable def c378tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c378tlll c378tllr
noncomputable def c378tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc4f0313c333f0cc000c4fc31
noncomputable def c378tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c37fc0d00c37f00dfc3c4000d3c034fc0d
noncomputable def c378tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c378tlrl c378tlrr
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c378tll c378tlr
noncomputable def c378trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c80c32f30c80032ccc34f30dfcc37c032
noncomputable def c378trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f8303ecc0f8c03ef0cc8003ec00fbc03e
noncomputable def c378trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c378trll c378trlr
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cf3333fcccf3c33cc0cc3c330cccffc3ecf0f8fc3ef30f80c3ec30f8cc3e0f0f83033
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c378t⟩
theorem c378tlll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlll.values = true := by
  decide +kernel
theorem c378tllr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tllr.values = true := by
  decide +kernel
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c378tlll c378tllr (by decide +kernel) c378tlll_closed c378tllr_closed
theorem c378tlrl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlrl.values = true := by
  decide +kernel
theorem c378tlrr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlrr.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c378tlrl c378tlrr (by decide +kernel) c378tlrl_closed c378tlrr_closed
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trll.values = true := by
  decide +kernel
theorem c378trlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trlr.values = true := by
  decide +kernel
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c378trll c378trlr (by decide +kernel) c378trll_closed c378trlr_closed
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 821508667
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0c0cc000d3c0340032003f00031000003000fc000f031
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 824708407
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3cc03320033400320c0f8f03100037f000000003000000c4f00d
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 3387908407
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfb8800863d01ec2666934fb880027b101e20001684078800262d3ee20021ec7717800042000000008a04002800040800000000400f158000100dc5e00010200000008615
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66733820000cccce08fb8d294a653ee28652994fb8b294a6500000430e08fb8810ca6501ec0432994fb8804ca6501ecca6693407b5299a4d01ec0132994fb88994a65
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33052793421) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d334dda000e86667b8003a194dda01f74a533180038994dda000eccd376807d8994cc601f68653318003804ccc600014cce678000099999e01f6043331807db294cc6
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f6ca6634c07dd2998d301f6043234c07d89998d301f6866634c0038999b4f000e8666d3c003b333b4f000f4a667b800380088b3000f4cced3c07d804c8d3
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992582126) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53688734) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14a6594ca19913334a5194a219413294ccd999810c009800200010000), (unpackWindows 5 3 5 0xfb3ee203c40038000), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33052793421) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992582126) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53688734) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 4667908407
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03400dc034c0d00c70310000c00f003c31
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c33f0cfc0f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 5947908407
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034032003700d303703130c7c000000c0000c7c31
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecfc8ff2ffc8cf2f3c80f230cbc32c3c83f2
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc333ffbffe00cfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33cc0f003f00ff03cccf
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 12347908407
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f33100034300d0f0c4fc31000c430313c0c43331
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f8003e0c0f80c3e000c800f23f034330d3cc3403f2
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c03c3c0f00c3c3c33000cc3033030cc000f
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 16187908407
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3fc303e000c803f2003f8f03100037f000000003000000c4f00d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 17467908407
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200fbc32f03403203cbc310037c000000c0000c4c0d
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30cfc3330fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 18747908407
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0fc803203c803e3037c310037c000000c0000c7c0d
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 22587908407
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34f00d3c334fccd000c4f031000003000fc000000d
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc30330cfcc30ff0ccf800fe03cc803f20c0f80cfe
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 8511108407
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c40c31fcc03f0c0000c7fc0000c03f0000000030000f0003300
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc00cf0c0f83c3e0c0ccfc0d3cc34f00d3ccc4000d030340032
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 11071108407
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30033c303e000c803320c0ccf03100037f000000003000000c4f00d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1039108467
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4fc003300310300cc00000c003c003c0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3333ccc0f30c380330c340320038c33
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 22786308487
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c03300313300fc00000c003c00c0c
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f30cf3330c34032c0ccf33
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1055108627
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc00e00ccc330c34f0d0cc400d3034032
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1087108627
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0f3c0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc03200f8c33303430d00c43310034f0d
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1039108667
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00310034cc00000c003c00fc0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33c3ccc333038f0ec0cf333
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 3586308687
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3f0031c0c70fc0000c0003f0cfc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3200cb03230c8c33
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 6146308687
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00310034cc00000c003c00fc0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2463108407
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c303cc000c73003c00c000003000f003f00
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30cc3333ccc00e03380323034f0d03c8033
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 15263108407
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340310034c0d3c03f000000c00f003cc0
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccf3330fc03303c800e0338c33
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1208708467
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f100fc400310c3c4f0f1fc03030cc0000030003c033f0cc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc00fef03f83033f00c8c03efcfc4000d000cbc03e
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 3771908407
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb3cd00c8c32003700d0000c0000c70cd
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccf3ff8c3303f8cfe0ffbc33
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 16571908407
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3f230f80fe0037c0d0000c0000c4032
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 3775108407
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc83f230cb3cd00c8332c33700d03340310000c0000343cd
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3fff30fccff3333fc3333ccffe33f83fe30cfcf3
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 16575108407
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340323c37f0df33400d3034f000000c0000c7c0d
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f30fcc0ff03f8c3300f8c3e3cf8f33
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 15298308447
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0c400dc037c0c0000c003030031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3330cbc3230cc0ff
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 15298308487
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c800dc03703200c4cccf330c0c0000c00f033031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 16635908407
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200034300d3c0340031000003000fc000f031
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc303f003fc00fe00fc8003e0c0f83033
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 22978308427
noncomputable def c408tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb52c002291005b2233a44a5a8000108005b0008a44b2ec002291296580004202da80001080b6580004200000000040000280004085d96000108176a0000420
noncomputable def c408tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x176a0111b4ca5a80446d317658111b4ca5960446d30b6a0111b4cb52d38ce9100028111b4cb52c88ce91005b4e33a44b2ed38ce910b658111b4c
noncomputable def c408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073890269764) c408tlll c408tllr
noncomputable def c408tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88cdc540004e33715000088cca040004e3328100000021c5576a4671b4ca5a919c6d32965c671b4c2d9719c6d31765c671b4c2da919c6d300000002281
noncomputable def c408tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cbb00085d1b52c0021746cbb4e3372db52d38cdcb405b00085d1b2ec88cdcb6d4b223372db2ec0021cb6d4b000872d016c88cdcb405b4e3372d
noncomputable def c408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24427661101) c408tlrl c408tlrr
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744954700) c408tll c408tlr
noncomputable def c408trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5960439b68b6a010e6da000a0439b68b65810e6da5d960439b6ad4b4e335d100000438e0805b4e335d1b2ec88cd746d4b22335d1b2ed38cd744000466e382
noncomputable def c408trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x467199f000a04466dd76a466e6daa5a919b9b68000011199f5d9719b9b6a965c66e6daa5a80439b68002c66e6da2d9719b9b68b6a466e6da
noncomputable def c408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1609003230938) c408trll c408trlr
noncomputable def c408trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da919c66de96a46719b75d9719c66de965c6719b72da919c66de96a01119b7000b19c66dcb6a01119b75d9604466de96581119b75da804466dcb65c6719b7
noncomputable def c408trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cb6ce338bbb51b38ce2eed46a2338bb000f38ce2ec056ce338bb000e88ce2ec056a2338bb015a00222eecb680088bbb51a00222eecb6a2338bb
noncomputable def c408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939559099) c408trrl c408trrr
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783161563575) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24463488465) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2719a2338ce204440040000), (unpackWindows 11 3 5 0x16a5acbb00b6a5a8bb50b6a52cb5d965b2c0028000), c408t⟩
theorem c408tlll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlll.values = true := by
  decide +kernel
theorem c408tllr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tllr.values = true := by
  decide +kernel
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073890269764) c408tlll c408tllr (by decide +kernel) c408tlll_closed c408tllr_closed
theorem c408tlrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrl.values = true := by
  decide +kernel
theorem c408tlrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrr.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24427661101) c408tlrl c408tlrr (by decide +kernel) c408tlrl_closed c408tlrr_closed
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744954700) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trll.values = true := by
  decide +kernel
theorem c408trlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trlr.values = true := by
  decide +kernel
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1609003230938) c408trll c408trlr (by decide +kernel) c408trll_closed c408trlr_closed
theorem c408trrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrl.values = true := by
  decide +kernel
theorem c408trrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrr.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939559099) c408trrl c408trrr (by decide +kernel) c408trrl_closed c408trrr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783161563575) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24463488465) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 22978308447
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34032c0370cd0f340310fc4ccc0000c003f3000d
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfffffcc0ff33fccf3f3ccc330cc8f32f0ccff3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 207588427
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 271588427
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 591588427
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 847588427
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc313c30031ff03cc0cf00c0cfc033003c00c000003000f0030c0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333003803333c83323cc8ff200c80cd0f34c0d03c400d3c34c32
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 911588427
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc30333c0cc000e0c0340032000cc00f1000c430313c00000003000030000c030000d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1231588427
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f300c800d303400e30c4c0c00c4c000003000f0000f1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 95588427
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 159588427
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 223588427
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 287588427
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 415588427
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 479588427
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 543588427
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 607588427
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 735588427
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 799588427
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 863588427
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30031c303cc030333003c00c000003000f003f00
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803330c83323cc8f0d033400d3cc40f13034032
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 927588427
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc30333c0cc000e0c0340032000cc00f1000c430313c00000003000030000c030000d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1055588427
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf300c0c03030c033033003c00c000003000f003f00
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330c34f0d00c80f1003433100c4c313cc4c0d
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1119588427
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1183588427
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c003f0030c00330003c000c003300000003000030000f000
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c0c330300c330303c0c30300f0c030c0333003cc00c00c
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197376) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d0c0340cf100fc4000d0f0c43331300c43031330c400f1
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f2000380c0e000c830320f034330d003340332
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197376) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1247588427
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f300c800d303400e30c4c0c00c4c000003000f0000f1
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 239588427
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c403130c7c31f000c0c00030003003c0c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3ef0f8c0300cb0320034c0df03403e
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 303588427
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc70031cc030f00cfc030f000fc003c00000000c0000c000300c
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c4000d0c3c730f13c3c700f1303c7f031cc0c4f031003c7c0f1
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fbc03ef00c8003ec00f80032c00c8f00d0c037300dfc034c032
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00fc0030c00f30030000f0003cc0f8f03efc0f8c003
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 879588427
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d333400df0c40f13034c0c00c4c000003000f000c31
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cfc3e0cf803e00cbc3230f8f3e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 943588427
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c4c31f0c7c0000030003000c0c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03e3037c0d00c8c3e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 127588427
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf80c330340f1003403200c400c3030c000003000f000c31
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 191588427
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 255588427
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 447588427
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc03030f00fc030c0f00030000030003003300
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0d00c803e03c400d00c4c313cc4c0d
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 511588427
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3030f0cc300cc0f3033003c00c000003000f003f00
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c30d3c3403203c400d30c43313cc4c0d
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 575588427
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33f00c303cc0f00330000030003000f00
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0320cc803e0034c0d30c4f3103c4f0d
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 639588427
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33f00c303cc0f00330000030003000f00
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c03200f80030034c0d30c4f3103c4f0d
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 767588427
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 831588427
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1087588427
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03ccf0d303430d00c8f3103c4c313c300310cc400d
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1151588427
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c003f0030c00330003c000c003300000003000030000f000
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30300c330303c0c30300f0c030c0333003cc00c00c
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197376) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd3003400f1033c403f1330c43c31000c4c0310c0c43331
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0332000f80c3e003340032330343c0d0cc343032
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197376) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1279588427
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300c800d303403e30c4c0c00c4c000003000f0000f1
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 2788447
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1000c4c031003c7300c0cc3330000000030000c033330c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb33320c0cb303200cc80ccd3333400cd00034c00d303340032
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 66788487
noncomputable def c449tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c260001081d0700004209c1c0001080002b16c81c000000004000028000408000a0432070b070000420
noncomputable def c449tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c1cc5b20b1d09810c82c9c2604320b2707010c82c9c260001080b07010c82c741c04320b0b09810c82c
noncomputable def c449tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995414963232) c449tlll c449tllr
noncomputable def c449tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2185400021872810000b61ca06709b16c82c9c1cc5b20b0b09b16c82c7426c5b20b00000002281
noncomputable def c449tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x160b62e6e60e8218b9b984e0862e6e613800089b90000b62d85405800089b983a000226e4058218b9b9
noncomputable def c449tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35173909) c449tlrl c449tlrr
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994795698220) c449tll c449tlr
noncomputable def c449trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x160b62d9360e8218b64d84e0862d936138000864d84e0b62e6e4058000864d83a00021934058218b64d
noncomputable def c449trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c260431709d07010c5c29c1c0431708002810c5c284e0b62d934000010c3820000c5b0e08b07010c5c2
noncomputable def c449trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261348038221) c449trll c449trlr
noncomputable def c449trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c26c5b1708b09b16c5c27426c5b1709d07316c5c29c260431708002b16c5c22c1cc5b170a707316c5c2
noncomputable def c449trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84e0b62dccc0582d8b73383a0b62dcce0e8218b73383a00021cce13800087330160862dcce138218b733
noncomputable def c449trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622354739) c449trrl c449trrr
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995416061378) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261348039097) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x18b6010c5b16862c0040000), (unpackWindows 11 3 5 0x1384dd09961384e107400584e0e741c58380028000), c449t⟩
theorem c449tlll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlll.values = true := by
  decide +kernel
theorem c449tllr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tllr.values = true := by
  decide +kernel
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995414963232) c449tlll c449tllr (by decide +kernel) c449tlll_closed c449tllr_closed
theorem c449tlrl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlrl.values = true := by
  decide +kernel
theorem c449tlrr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlrr.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35173909) c449tlrl c449tlrr (by decide +kernel) c449tlrl_closed c449tlrr_closed
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994795698220) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trll.values = true := by
  decide +kernel
theorem c449trlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trlr.values = true := by
  decide +kernel
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261348038221) c449trll c449trlr (by decide +kernel) c449trll_closed c449trlr_closed
theorem c449trrl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trrl.values = true := by
  decide +kernel
theorem c449trrr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trrr.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622354739) c449trrl c449trrr (by decide +kernel) c449trrl_closed c449trrr_closed
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995416061378) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261348039097) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 130788487
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1c00c400f1c03c4f00cfc030300c000003000cc0300031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc003f000f0032300cbc03200037000dcc3c4f0f1fc3c40032
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 386788487
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00d00c80310000c0030300f1
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 453988487
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 457188487
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 460388487
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 463588487
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c0320034c0d003803130c7c000000c0030300f1
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 469988487
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 473188487
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 476388487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b0030034c0d00c803130c7c000000c0030300f1
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 479588487
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c0320034c0d003803130c7c000000c0030300f1
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 485988487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030034c0d00c803130c7c000000c0030300f1
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 489188487
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030034c0d00c803130c7c000000c0030300f1
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 492388487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f13c3003130c7f00f303c000000c003c00c0c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cf3200fb00300c8c323034f0d0334332
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 495588487
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c0320034c0d00f803130c7c000000c0030300f1
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 501988487
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31f300c0c3c33f000303c000000c003c00cc0
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30c03200fb003303430d3cc40f10034f0d
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 505188487
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030034c0d00c803130c7c000000c0030300f1
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 511588487
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c43313030f0c00c7f003303c000000c003c03cc0
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c03ec00f3030c34f0d03c400d3034032
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 514788487
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c33200c8c323cc800d00c40f130300003000f003c300cd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1858788487
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c032c00cc0300c40f10000c00303000d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 3138788487
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c032c00cc0300c40f10000c00303000d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 8258788487
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c032c00cc0300c40f10000c00303000d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 9538788487
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c032c00cc0300c40f10000c00303000d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 10818788487
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c032c00cc0300c40f10000c00303000d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 14658788487
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc032c00cc0300c40f10000c00303000d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 17218788487
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f10034c0c0000c003c00f0c
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0cf03c30f00330c83323cc8c03
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 21058788487
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c40c00000c003c00cc0
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0cf03c30f003003430d00c8c03
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 22338788487
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc032c00cc0300c40f10000c00303000d
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 23618788487
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc833200340f10fc43cd3f30f0c3330f000000c003030031
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0c03fccff3033c0f00333c8ff2300f0c3
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 706788487
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34c00d000c400f1033c7300c0cc3330000000030000c033330c
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30cccb3332300cc3032cc0c8cccd303340ccd000c80332
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 773988487
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3033c0c33000c0c303cc03c00300cc00c000003000f003f00
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c400dc3c7f3103c4cf1ccc7c310cc7031fc3003130c4f31
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c8ccdf3370320334f0dfc3430d3037c0dcc370cd
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3fc3b30e3c3b033f03b00e303bf32ccc8f32003830e
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 777188487
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c4f310cc733103c7cf1
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8ccdf3340cd3c37f0dc334032
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f33c3bf0ec0cfc0e0c3b00efcc800e303b30e
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 780388487
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40031cc0c4300c0000030003c003300c
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc000e30038003200034300dcc0370032
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 783588487
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cd3037c0d3c37cf100370f13cc40f133c700d
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00eccc8f32fcc8c32f0c80323337ccdc0c8332
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333c3bf0ef03830ecc38033
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 789988487
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c003300cf030f00fc00c000003000f003cc0
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c400dc0340f1c3c7c31c0c4c313cc4cf1
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc833230cbc32cccbccd00cb0cdfc340cd3337032
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f300cf0330ccf30e3c3bc0ec038c0e0c3bf0e
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 793188487
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c3400dc034c0dc3c4cf1f0c4f3103c7cf1
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332f33403203370cd3337032
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f03830e003b00e303b30e
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 796388487
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c4c0cf030f0c3c03f000000c00f003cc0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c3400dc034c0dc3c4cf130c4f3103c7cf1
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332f33403203370cd3337032
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f03830e003b00e303b30e
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 805988487
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dc034c0df034cf1f3c40f130c4f31c3c400d
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbccd00cb0cdfc340cd3337032
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf3efcfb033f0f833e00fb03e30fb33e
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 809188487
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cf1003700d03c70f1f0c4f31fcc4cf1
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbccd00cb0cdfc340cd3337032
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf3efcfb033f0f833e00fb03e30fb33e
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 812388487
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc3400cd0c0340cf100037300dcc0c4330c000c4f0000000030000c03000f1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ccccf3330f8003e300f8c0330cccb303200cc8003203334cccd0c0cb3332
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 815588487
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c7f0cf030f0c00c7f00f303c000000c003c00c0c
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d0337c0dc034c0d3c34cf1f3c40f13cc7f31c3c400d
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30fbf32ccc8f3200f8c32f0c80323337ccdc0c8332
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff33ccccf33c3cf03330ccf3e0cfb33efcfbc33
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 821988487
noncomputable def c490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c03cc0000c00c3003c000000030003c000fc00
noncomputable def c490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3c0303c0c3f030fcc0033003cc0cf300300c
noncomputable def c490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c490tlll c490tllr
noncomputable def c490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1003c730f1033c40331000c73031cf0c73331
noncomputable def c490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc34c30df0c373c0d0c037300d0f034030d
noncomputable def c490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c490tlrl c490tlrr
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c490tll c490tlr
noncomputable def c490trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd03334cccdf333430cd00334c0cdf033730cd
noncomputable def c490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33200cc83332ccccb3c32000c80c320f0c8fc32
noncomputable def c490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c490trll c490trlr
noncomputable def c490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03300cf8c33ef0cf8cc3e300fbc03e030fbcc3e
noncomputable def c490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cfc0f3333cfc333330cfcc3330cccc0f3
noncomputable def c490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c490trrl c490trrr
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0x3f30fc300), c490t⟩
theorem c490tlll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlll.values = true := by
  decide +kernel
theorem c490tllr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tllr.values = true := by
  decide +kernel
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c490tlll c490tllr (by decide +kernel) c490tlll_closed c490tllr_closed
theorem c490tlrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrl.values = true := by
  decide +kernel
theorem c490tlrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrr.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c490tlrl c490tlrr (by decide +kernel) c490tlrl_closed c490tlrr_closed
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trll.values = true := by
  decide +kernel
theorem c490trlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trlr.values = true := by
  decide +kernel
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c490trll c490trlr (by decide +kernel) c490trll_closed c490trlr_closed
theorem c490trrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrl.values = true := by
  decide +kernel
theorem c490trrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrr.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c490trrl c490trrr (by decide +kernel) c490trrl_closed c490trrr_closed
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 825188487
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c4c0cf030f0c3c03f000000c00f003cc0
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c3400dc034c0dc3c4cf130c4f3103c7cf1
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332f33403203370cd3337032
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf3efcfb033f0f833e00fb03e30fb33e
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part042
