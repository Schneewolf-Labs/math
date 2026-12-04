import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2931M : Machine 4 := unpackMachine4 19009895487
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f3f40f2f0ffffc00c43fc0000c3c3ff0cfd
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 21569895487
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f2f0cc0310000c3c0ff0cfd
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 22849895487
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40310cc4f3c00003c030f03fc
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff333ff40f2f0cfcf3
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 25409895487
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c43f133f43fc0000c3c33f0ffc
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 8769903487
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c43f133f4cfc0000c3c3cf0ffc
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcf303c83f2f0cfff3
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 10049903487
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f4f3d33f0ffc0000c3c3cf0031
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333ff40f20fcbcf3
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 12609903487
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff40f20fc4cfd0ff4ffc00c4f3c0000c3c33f00f1
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 15169903487
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f0cfc3f3ff7ffd33f7cfd0ff40f2
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 16449903487
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff433fd0c3f4f0fdfc3f4003103fc433fc00000303c0fff3f03d
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc0ff23c0ccf0ff3fff7fffdfcff40ffd0fff400f2
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 19009903487
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f4ffc0000c3c33f0031
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f23ff7ffd03cbc33
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 21569903487
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cc0f20fcbc3f33f40310fc4cfc0000c3c3ff03fd
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 22849903487
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd03cbc3333f40310fc4cfc0000c3c3ff03fd
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 25409903487
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20fc4cfd0ff4ffc0000c3c33f0031
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 1099511487
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3303c800e033803d33f4c3c0000c0000c4032
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 1109111487
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3303c83cefccc03133f4c3c00003003cf0ffd
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 1112311487
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3303c83cefccc33133f4f3c0000c3c00c4ffd
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 1115511487
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc3ce0cc80f2f0cccfd00c433d30f00003300fc03cf0ffd
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 1128311487
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c83fe00c400030f0cfd
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 1131511487
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f40310003c0030f0c3d
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 1141111487
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0f20ffbf3333f40310cc4c3c00003c03cf0ffd
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 3649919487
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f43f100c703133f000030f3c3c3ff303d
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333cfcf203c8cf20fc83f3
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 8769919487
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff3303cbc33f3cc03133f4c3c00003003cf0ffd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 10049919487
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff3303cbc33f3cc33133f4f3c0000c3c00c4ffd
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 12609919487
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803333f4ffd03c8ffc00c4f3c0000c3c33f00f1
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcf3c3ff0ff33c00f303fcf30ccff33ffcfc0f
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 15169919487
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff03cbc33f0fccff
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 16449919487
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff03cbc3300c400030f0cfd
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 19009919487
noncomputable def c2957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd03c80310000c3c33f7c33
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2957t⟩
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  decide +kernel
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 21569919487
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffccc0f2f0cfcf333f40310cc4c3c00003c03cf0ffd
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 22849919487
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0cc0f20fcbc3f33f40310fc4cfc0000c3c3ff0ffd
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 25409919487
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83f133f4ffc0000c3c33f0031
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 1160295487
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00c3c00000c03300f3c
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccccec3f73fd03c8fce
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 1163439487
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c800dc034032f0f00310000c0030f3031
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cef3c800ec038cce
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 1163495487
noncomputable def c2963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x331000c700313ccf0333ccccf3f33c0c0f0c0c0f030000c0000003000c0303303c
noncomputable def c2963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2303cbc0f2003c80032c00cb00f2000f4f331fccc4333130cc7c331cccc7003d
noncomputable def c2963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c2963tll c2963tlr
noncomputable def c2963trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce3033bc0ce30c38030ec0c3bc30ec0038fcf2ff3c83cf2333cbccf2cf3c8c00e
noncomputable def c2963trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f33c0ccf0f33cf3833ceccf3bf3ce3f3383ccecf338ccce0333b0ccef333bfcce
noncomputable def c2963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2963trl c2963trr
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2963t⟩
theorem c2963tll_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tll.values = true := by
  decide +kernel
theorem c2963tlr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tlr.values = true := by
  decide +kernel
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c2963tll c2963tlr (by decide +kernel) c2963tll_closed c2963tlr_closed
theorem c2963trl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trl.values = true := by
  decide +kernel
theorem c2963trr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trr.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2963trl c2963trr (by decide +kernel) c2963trl_closed c2963trr_closed
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 1172967487
noncomputable def c2964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff333f3bc3333cccce00c40f20cf00000c00c3c3cf03ce
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2964t⟩
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  decide +kernel
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 1176175487
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f380f2333bc330cc4f3c00c43c000000c030f030d
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 1176191487
noncomputable def c2966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8cce00c400030f030d
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2966t⟩
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  decide +kernel
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 1176215487
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33f3bc33fccc30d03c8f3c0000c3c00c4cce
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 1176223487
noncomputable def c2968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33f3bc33fccc30d03c8f3c0000c3c00c4cce
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  decide +kernel
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 1176231487
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce03c8ccef0cc30d00c400d30f00003000f003cf0032
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 1176239487
noncomputable def c2970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333f38033fccc30d03c8f3c0000c3c00c4cce
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2970t⟩
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  decide +kernel
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 1176255487
noncomputable def c2971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f233380310000cc030f033d
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2971t⟩
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  decide +kernel
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 1176263487
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce33383cef0cc33d33c4ff100c400030f0f3c0cc40f2
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 1176271487
noncomputable def c2973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfcf203c8cf2333833d3cf7c3c0000c3c00c7f3d
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2973t⟩
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  decide +kernel
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 1176279487
noncomputable def c2974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff333f3bc3333cccce0cf40f200c400030f0f3c0cc43ce
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2974t⟩
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  decide +kernel
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 1176295487
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf330cf40310cc4c3c00000c03cf00f2
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 1176311487
noncomputable def c2976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33f3bc33fccc33d03c8f3c0000c3c00c4cce
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2976t⟩
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  decide +kernel
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 1179375487
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34f3c00c4f000000c000c00c3c
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce03c830e333bc33
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 1179383487
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340310cc4c3c0000c003c00f3c
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce03c830e333bc33
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 1179391487
noncomputable def c2979t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c0cc00f2030c8033200c3800310303430c00000033000c0f0030d
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2979t⟩
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  decide +kernel
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 1179399487
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c400d00c8c3c0000c003c00f3c
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333338fce00cc333
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 1179415487
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc03200c400d30f00003000f003cf00f2
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 1179423487
noncomputable def c2982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc03200c400d30f00003000f003cf00f2
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  decide +kernel
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 1179439487
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310034c3c0000c003c00f3c
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc0330c38cce3f3bc33
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 1179471487
noncomputable def c2984tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b55ca52c48055600370e0003ca52c480557294b122b558000db4000000004000038002894ad560003692b558009c38
noncomputable def c2984tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x381aec580556975b122b55a5d6c48ad5604bb160155bad2c480557694b122b55da52c48000eeb4b122b55bad2c48
noncomputable def c2984tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034234952) c2984tlll c2984tllr
noncomputable def c2984tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaca58aad002a06e2ab415aa5d8aadad6a9762ab415a8138aad0000d762a740004a58a9d00016962a76b5a8138aad
noncomputable def c2984tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a52382056aeb62ab6b5abad8aad00000114e0ab5ada58aadad6b2962ab400ada58aad056b6962ab400abad8aad
noncomputable def c2984tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93090843309) c2984tlrl c2984tlrr
noncomputable def c2984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2984tll c2984tlr
noncomputable def c2984trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5aca529560001294a55800aca52956056b294a55ab5a812eb2e0000d758e0800001aeb1e056a04bacb8003800d746
noncomputable def c2984trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15aa5d6956056aeb4a55ab5abad2956002a975a5580003ad2956002b694a55815ada52956ad6b694a55800abad2956
noncomputable def c2984trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94710102) c2984trll c2984trlr
noncomputable def c2984trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ada525e2056b294978ab5aca525e2002b694978800a81ae5e2ad6a002578815a800d5e2ad6a04b978800aca525e2
noncomputable def c2984trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e20001a2eb55800976eaaf6000120c15aa5d65e2002aeb4978815abad25e2ad6aeb4978ab5aa5d65e2
noncomputable def c2984trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979325617634) c2984trrl c2984trrr
noncomputable def c2984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979270584662) c2984trl c2984trr
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94708610) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x12eb3ad2b4a529480d7012e001a00240010000), (unpackWindows 6 3 5 0x2b5a82b5002b5aac0038000), c2984t⟩
theorem c2984tlll_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tlll.values = true := by
  decide +kernel
theorem c2984tllr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tllr.values = true := by
  decide +kernel
theorem c2984tll_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034234952) c2984tlll c2984tllr (by decide +kernel) c2984tlll_closed c2984tllr_closed
theorem c2984tlrl_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tlrl.values = true := by
  decide +kernel
theorem c2984tlrr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tlrr.values = true := by
  decide +kernel
theorem c2984tlr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93090843309) c2984tlrl c2984tlrr (by decide +kernel) c2984tlrl_closed c2984tlrr_closed
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2984tll c2984tlr (by decide +kernel) c2984tll_closed c2984tlr_closed
theorem c2984trll_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trll.values = true := by
  decide +kernel
theorem c2984trlr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trlr.values = true := by
  decide +kernel
theorem c2984trl_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94710102) c2984trll c2984trlr (by decide +kernel) c2984trll_closed c2984trlr_closed
theorem c2984trrl_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trrl.values = true := by
  decide +kernel
theorem c2984trrr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trrr.values = true := by
  decide +kernel
theorem c2984trr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979325617634) c2984trrl c2984trrr (by decide +kernel) c2984trrl_closed c2984trrr_closed
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979270584662) c2984trl c2984trr (by decide +kernel) c2984trl_closed c2984trr_closed
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94708610) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 1179495487
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00310cc40c00000c003c00c3c
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce03c830e333bc33
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 1179511487
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc03200c403d30f00003000f003cf00f2
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 3742567487
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233cb03103c70f133f3cfc0000c3cf0f0031
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f333bcce0fc8ff2ffcbc33
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 5022567487
noncomputable def c2988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f333bc3300c400030f00f2
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  decide +kernel
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 8862567487
noncomputable def c2989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc0f23338f3c0000c3c00c4fce
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2989t⟩
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  decide +kernel
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 10142567487
noncomputable def c2990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc0f23338f3c0000c3c00c4fce
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  decide +kernel
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 16542567487
noncomputable def c2991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcf3ffcc3333f3bc33fccccce3fc40f200c400030f0f3c33c43ce
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  decide +kernel
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 17822567487
noncomputable def c2992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc33333bcce0cfc0f233cbc3c0000c3c00c7cf2
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2992t⟩
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  decide +kernel
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 21662567487
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccfcef0cfcf303c80310cc4c3c00000c03cf0cce
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 6324967487
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffc00c70310ff33fc0000c3cf0f0ffc
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fcfe33cbcf233f8033
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 8884967487
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80310cc40f20cf0f3c00003c030f03fc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcfff3333ccf33ffbc33fccfcf3
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 11444967487
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80310cc4f3c00000c030f03fc
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff3333f8ffef0cfcf3
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 12724967487
noncomputable def c2997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fcf3f0cff33ffccffe03c8cfe0ff000030f0f3c00c4033
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2997t⟩
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  decide +kernel
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 15284967487
noncomputable def c2998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe03c8cfef0ccffcfff3c3c0000c3c0ff0031
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2998t⟩
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  decide +kernel
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 19124967487
noncomputable def c2999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3333fbcfef0ffffc00c43fc0000c3c3ff00f2
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2999t⟩
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  decide +kernel
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 21684967487
noncomputable def c3000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef0cc0310000c3c0ff00f2
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3000t⟩
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  decide +kernel
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 24244967487
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80310cc4f3c00003c030f03fc
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff330ff8ffef0cfcf3
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 25524967487
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803103c83fc0000c3c33f0ffc
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 1208183487
noncomputable def c3003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f340f233f800d0000c3c00c40cd
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3003t⟩
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  decide +kernel
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 1208215487
noncomputable def c3004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefccc0310f34c3c00003003cf00f2
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3004t⟩
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  decide +kernel
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 1208223487
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefccc3310f34f3c0000c3c00c40f2
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 1208231487
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c400d3300fc00000c003c00c3c
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccfe00c833203c8ffe
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 1208239487
noncomputable def c3007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcc3333ffbc33fccc3cd03c8f3c0000c3c00c4cfe
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3007t⟩
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  decide +kernel
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 1208263487
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303c8ffdfff4cfef3f7c3d33f40310000c3cf0c43fd
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 1208271487
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8cfe00c400030f03fd
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 1208295487
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf330ff40310cc4c3c00003c03cf00f2
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 5051367487
noncomputable def c3011tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040000045382dcf6d8b6750f3d80009e4dcf60002790f3d812d9d4dcf604b6750003816d9c4000000004000038002794000ed8b6710f3db62d9d4
noncomputable def c3011tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x373b362dac63cf60025b38f3b012dac6dcec04b6b18f3b362dac6dcec0003298f3b0000cae000116c4e08000016d89e0000d8b6278003800b6be
noncomputable def c3011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47911810) c3011tll c3011tlr
noncomputable def c3011trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e6006776a7b98019dda9ee696d7768079c5b5dda9ee716d7768f3dc5b16cedcf716c5b3b73da5b16ce000e96c5b38f3da5b16ce000f16c5b38079a5b5dda
noncomputable def c3011trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79c5b1b379ee716c6cdc079800bb3701e696c6cde7b9a5b1b379ee6000120c077800058b9ee604b63b8079b62d8ee9ee6d8b63ba7b98009b37
noncomputable def c3011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32616143086) c3011trl c3011trr
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3796080039630) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b14b62d8b40b6812d001600240010000), (unpackWindows 6 3 5 0x373d9e7b9ee603cc0038000), c3011t⟩
theorem c3011tll_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tll.values = true := by
  decide +kernel
theorem c3011tlr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tlr.values = true := by
  decide +kernel
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47911810) c3011tll c3011tlr (by decide +kernel) c3011tll_closed c3011tlr_closed
theorem c3011trl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trl.values = true := by
  decide +kernel
theorem c3011trr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trr.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32616143086) c3011trl c3011trr (by decide +kernel) c3011trl_closed c3011trr_closed
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3796080039630) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 15291367487
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3ab72d9e4000edcb6710f3a812d9e4acea04b6790f3a8000bac000000004000038002794acea0002e90003816d9c4
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe96e5b38000372d89e000e002daf800065b138200000008a0400000453820000b6c4e08000016d89e
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970698832356) c3012tll c3012tlr
noncomputable def c3012trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3a80096de9d6604b7358079b72dcd69d66dcb735ab3ae5b96ceacea96e5b38003e5b96ce3ceb96e5b38079812dcd6
noncomputable def c3012trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6796e6ade759a5b9ab701e796e6adc079800bab79d6e000120c077800058b9d660026adc079a5b9ab7
noncomputable def c3012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970641012446) c3012trl c3012trr
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046535182030) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b94b72dcb40b6812d001600240010000), (unpackWindows 6 3 5 0x2b3a9e759d6603cc0038000), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970698832356) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012trl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trl.values = true := by
  decide +kernel
theorem c3012trr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trr.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970641012446) c3012trl c3012trr (by decide +kernel) c3012trl_closed c3012trr_closed
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046535182030) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 17851367487
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc3f80ff2fc0f830fe0fff0003100000303c0cff000f2
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffffffe3c0ccf0ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 5054567487
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff833fe0c3f800fef03f803fe03fc80031003c833fc00000303c0fff3c03e
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3ffccf0cf3cf3c03f33cfccf033f3ff83ffe3c3cc0ff3
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 8894567487
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333ffbc33f3cc03103c8c3c00003003cf0cfe
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 10174567487
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333ffbc33f3cc33103c8f3c0000c3c00c4cfe
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 17854567487
noncomputable def c3017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33fbc3300c400030f00f2
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3017t⟩
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  decide +kernel
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 21694567487
noncomputable def c3018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccffef0cfcf303c80310cc4c3c00003c03cf0cfe
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3018t⟩
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  decide +kernel
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 3777775487
noncomputable def c3019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf2c3c8cf2f0cf031c037c3c0000c3c00c40f2
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3019t⟩
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  decide +kernel
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 3777815487
noncomputable def c3020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0340f2f0cc0310000c0030f000d
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3020t⟩
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  decide +kernel
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 3777895487
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00c3c00000c03300f3c
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc33c3f73fd03cbf33
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 5070567487
noncomputable def c3022tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2529483000194a520c0080133a663b28000120e96a000048300000114e0a14b0000a2600000000400003800279400000008a040760000a2e
noncomputable def c3022tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x826799d3042804cf36c10a0009b4f01d8002674e14b00099d3000e04cf2cc003800b63f000199e520c077800058b000099e607c0004f33cc3
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83006595) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x333ca6799e6604ce794e5294a5200240010000), (unpackWindows 6 3 5 0x214b0214002003b00038000), c3022t⟩
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  decide +kernel
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83006595) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 5080167487
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83313cc40310000c3c3cf0c31
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fcf3333fc33cc380cec33bf33
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 8897767487
noncomputable def c3024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff333cfcf3ffcfc3300c40f20cf00000c00c3c3cf3f33
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3024t⟩
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  decide +kernel
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 10177775487
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffccc0f2f0cfcf30cc4f3c00c43c000000c030f030d
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 10177783487
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d03c70f13037cfc00c7c3c0000c3c33f3031
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2f0cfc0ff3c83f2fc340f233c8ff2
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 10177791487
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf03cbc3300c400030f030d
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 10177799487
noncomputable def c3028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc30d0000c3c00c40f2
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3028t⟩
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  decide +kernel
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 10177815487
noncomputable def c3029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc30d03c8f3c0000c3c00c7c33
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3029t⟩
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  decide +kernel
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 10177823487
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc30d03c8f3c0000c3c00c7c33
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 10177831487
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff3303cbc33f3cc30d00c400d30f00003000f003cf0032
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 10177839487
noncomputable def c3032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f300cc30d03c8f3c0000c3c00c7c33
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  decide +kernel
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 10177855487
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f2f0cc0310000cc030f033d
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 10177871487
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf203c8cf2f0cc33d3cf7c3c0000c3c00c7f3d
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 10177879487
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff333cfcf3ffcfc330cf40f200c400030f0f3c0cc7f33
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 10177895487
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff30cf40310cc4c3c00000c03cf00f2
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 10177903487
noncomputable def c3037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fd0fc4c3d0cf4ffc00c4f3c0000c3c33f00f1
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff30fcbc33fccfc0f
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  decide +kernel
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 10177911487
noncomputable def c3038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc33d03c8f3c0000c3c00c7c33
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3038t⟩
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  decide +kernel
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 10177919487
noncomputable def c3039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0cc33d03c8f3c0000c3c00c7f33
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3039t⟩
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  decide +kernel
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 11460967487
noncomputable def c3040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffccc30ef0cfcf30cc4f3c00c43c000000c030f00f2
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3040t⟩
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  decide +kernel
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 11464167487
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c70f103cbcfc00c7c3c0000c3c33f3031
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0ef0cfc0ff03830e3fcbff23038f0e
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 11467367487
noncomputable def c3042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c3bc3300c400030f00f2
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3042t⟩
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  decide +kernel
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 11470567487
noncomputable def c3043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc0f20000c3c00c430e
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3043t⟩
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  decide +kernel
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 11476967487
noncomputable def c3044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc0f20c38f3c0000c3c00c7c33
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3044t⟩
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  decide +kernel
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 11480167487
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc0f20c38f3c0000c3c00c7c33
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 11486567487
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f300cc0f20c38f3c0000c3c00c7c33
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 11499367487
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3e0cf8f3ef0cc0f233cbc3c0000c3c00c7cf2
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 11508967487
noncomputable def c3048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff303c80310cc4c3c00000c03cf033e
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3048t⟩
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  decide +kernel
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 11515367487
noncomputable def c3049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffcc0f20cf8f3c0000c3c00c7c33
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3049t⟩
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  decide +kernel
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 11518567487
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0cc0f20cf8f3c0000c3c00c7f33
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 16577823487
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0340f2f0cc00d0000c3c00c4c0d
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 16577903487
noncomputable def c3052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff4f0fdfc0f430fdfc3f4003103fc433fc00000303c0fff0f03d
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fffffd003c83ffdfcff40ffd3fff40ff2
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3052t⟩
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tl.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 17915367487
noncomputable def c3053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe3c0fbf03e0c3f80031003c833fc00000303c0fff00ff2
noncomputable def c3053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc3ffe3fffbf3fe0cff8f3fe03ffbfffe
noncomputable def c3053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3053tl c3053tr
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3053t⟩
theorem c3053tl_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053tl.values = true := by
  decide +kernel
theorem c3053tr_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053tr.values = true := by
  decide +kernel
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3053tl c3053tr (by decide +kernel) c3053tl_closed c3053tr_closed
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 21697767487
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03cbc330ff000030f0031
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 22977775487
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fcfcff033fc303f3c0fcccff3303c003f3003c00000003c0c0f300fc
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd30337c0cd00f37c3f10033703f1c00c403f130fc700cd
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff20ffcb0ff2f03c80ff233fc800f2c03c8f3cd0cf3733cdfcf34c0f2
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffc03fc30ffcc3fc303fcc0fc30333ffcbfff23c0cc00ff
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 22977783487
noncomputable def c3056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f340f2f0cc00d0000c3c00c40cd
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3056t⟩
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  decide +kernel
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 22977815487
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc0310f34c3c00003003cf00f2
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 22977823487
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc3310f34f3c0000c3c00c40f2
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 22977831487
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c400d3300fc00000c003c00c3c
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc3300c833203cbf33
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 22977839487
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f3f0cc3cd03c8f3c0000c3c00c4333
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 22977855487
noncomputable def c3061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc0f23ff7ffdf0cfcfd00c4cfd33f000030f3c3cf3f03fd
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  decide +kernel
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 22977879487
noncomputable def c3062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03cbc3300c400030f03fd
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3062t⟩
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  decide +kernel
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 22977895487
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff30ff40310cc4c3c00003c03cf00f2
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 22977903487
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3303c83f2f0fc3fd0fc4cfd3ff000030f0cfc00c4ffd
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 22977919487
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3fd0000c3c00c40f2
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 24276967487
noncomputable def c3066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc03103c8c3c00003003cf03ce
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3066t⟩
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  decide +kernel
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 24280167487
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc33103c8f3c0000c3c00c43ce
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 24308967487
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff303c80310cc4c3c00003c03cf03fe
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 1038591547
noncomputable def c3069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f30c380f200380330cc4f3c00c43c000000c030f00cd
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3069t⟩
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  decide +kernel
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 4865799547
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c00330003c00f2033340032033c8000d000c403310c0f000000c00000c00ccf000cd
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 15380999547
noncomputable def c3071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f3803f03c8ff103340ce3cc403130c4c3c00003003cf0cf1
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3071t⟩
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  decide +kernel
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 15384199547
noncomputable def c3072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f3803f03c8ff103340ce3cc4c310cc4f3c0000c3c00c4cf1
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3072t⟩
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  decide +kernel
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 15412999547
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3fe00fc0f23fc40cd03f8f3130c43313cf00000f00c3c00c4cf1
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 15416199547
noncomputable def c3074tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11bb647400001378c904960001224000004d91d00009bb647574780002817d1e0000a0400381376c4000000004000038002694000f78ddb100000002281
noncomputable def c3074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12596f1a5d5d1e5bc69757478005a5d7d1e00169741258009a5d049778de345747de378d1049602de34574780b78d17d1e02de345f47de378d1
noncomputable def c3074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98793673) c3074tll c3074tlr
noncomputable def c3074trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3e80016efa4ba16f1bbe00245bc6eb800946f1bae92e80016ef800026f138200011bc4e09f47c6f1a5d04971bc6975747c6f1a5d00000114e080090009bae
noncomputable def c3074trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24ba5e377c7a3e978ddf1c0095e375b792e802ddf1e8fa00b77c792e80001e9c00900025b792e91bc6efa8fa46f1bbea3e80001e5c00901375b7
noncomputable def c3074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815911992254) c3074trl c3074trr
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149520972381) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e37026e02de37896f1001200140010000), (unpackWindows 7 3 5 0x147d24ba00127d1eba3c1258000), c3074t⟩
theorem c3074tll_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tll.values = true := by
  decide +kernel
theorem c3074tlr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tlr.values = true := by
  decide +kernel
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98793673) c3074tll c3074tlr (by decide +kernel) c3074tll_closed c3074tlr_closed
theorem c3074trl_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074trl.values = true := by
  decide +kernel
theorem c3074trr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074trr.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815911992254) c3074trl c3074trr (by decide +kernel) c3074trl_closed c3074trr_closed
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149520972381) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 16705799547
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370313037c3c0003c0030f0031
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00300ff0f23334c3203c8cf2
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 17025799547
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300300fc0f20334c32000c0310037c000000c0030f0c0d
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 18305799547
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c0f20fcbc03033403103c4c3c000003c33f03cd
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 18945799547
noncomputable def c3078tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31c00c733fc3c3f033fc3cff300fc0c3f3303c00000303c003f330fc
noncomputable def c3078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcd30f3433cdccf34c0cd00f3400cdc0fc4c3f1c033703cd
noncomputable def c3078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3078tll c3078tlr
noncomputable def c3078trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cf3ff233fc83ff20c0ccc0f203fc800f20ff373fcdc03cb0ff2
noncomputable def c3078trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ffcc3ff0c3ff30ff00ffc00ffc03ff303fc00fc303f3c0fcc0ff
noncomputable def c3078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c3078trl c3078trr
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3078t⟩
theorem c3078tll_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tll.values = true := by
  decide +kernel
theorem c3078tlr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tlr.values = true := by
  decide +kernel
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3078tll c3078tlr (by decide +kernel) c3078tll_closed c3078tlr_closed
theorem c3078trl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trl.values = true := by
  decide +kernel
theorem c3078trr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078trr.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c3078trl c3078trr (by decide +kernel) c3078trl_closed c3078trr_closed
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 4097839547
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f03c80030c0c00d0334c3c0000c0000c4032
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 16897839547
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3203c830300c4c0d0003c0030f00cd
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 2113839547
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f03c80cd3334cf200c4f3cfcf0c3c00000c0f0f0331
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 8513839547
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f33340f233cbf3c00c7c3c0000c3c3cf00cd
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 9793839547
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f33340f233cbf3c00c7c3c0000c3c3cf00cd
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 11073839547
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc400df0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f33c80330cccc323cc8ccd3c340cd00c80f2
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 21313839547
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f03c80cd3334cf200c4f3cfcf0c3c00000c0f0f0331
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 22593839547
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cfc3ff3ffc3cf3f3c0000c3cf0f0cfc
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3f23fc83333f340f20334ccd0f34cf2
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 23873839547
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33340f233cbf3c00c7c3c0000c3c3cf00cd
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 4737839547
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cbccdc334ccdc0cb00dc0c400df0f00003000c3c00c40cd
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03ccf3f3cc30f3ccc333ccccc3300cf033f0cff33
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 8577839547
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0cd0000c3c00c40f2
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 9857839547
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333cc00f30340cd0000c3c00c40f2
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 17537839547
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f0ccfc3203c8cf30334c0df034c3c0003c0000c4c32
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 21377839547
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f340310334cfc0000c3c3ff00f2
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 22657839547
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10334ccd33f0ffc0000c3c3cf0031
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff303c83f20ccfc3f
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 1310663547
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4c3c00000c00f00f3c
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f380fdffc4c3d3cf40f2
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 2590663547
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfdc3c4c3df0f4031f0c4cfc0000c3cf3f00f1
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f333bcce0c3c3f23fcbffd0ff4ffd03cbff2
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 3870663547
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03f40f2333bc310000c3c00c4c3d
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 7710663547
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fce03f4c3d3cf40f2f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 8990663547
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fce03f4c3d3cf40f2f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 16670663547
noncomputable def c3099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40310000c3cf0f3c31
noncomputable def c3099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce03c8cf2f3cbcce
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3099t⟩
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tl.values = true := by
  decide +kernel
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tr.values = true := by
  decide +kernel
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 20510663547
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c310cc4f3c00000c030f0031
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f380fdffc4c3d3cf40f2
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 21790663547
noncomputable def c3101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3dffc40f1f3c4c3df0c4ffc00c4f3c0000c3c33f3f31
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3fff3bcce3f3833f0fcbffd03c83fd33f7cfd3ff4cce
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3101t⟩
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 23070663547
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce03f4c3d3cf40f2f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
