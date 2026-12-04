import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c237M : Machine 4 := unpackMachine4 5506373547
noncomputable def c237tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6f28b6291cabca2d8a472aed8b6290002ca2d8a42a6f28b6290002b62d8a42a6ed8b6290000362d100000000004000001a2d100000a001a292e9bb62d8a4
noncomputable def c237tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c004a8a00000002281729d28b68a0a970012a28ba5c004a8a1ca7362da282a5d28b68a0a97362da28ba6e004a291cab80128a4ba5cd8b68a2e974a2da28
noncomputable def c237tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936556708) c237tlll c237tllr
noncomputable def c237tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b940952ee54e50254bb901520952ee53748254bb955d20952ee5574c5b4bb94b9516d2ee4054c5b4bb900000345a5400045b16954dd316d2ee54e545b4bb9
noncomputable def c237tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048a000a68b522957482516dd4b940945b754e502516dd539516c5b7405482516dd4dd316c5b75574c5b16dd4b9516c5b7537482516dd
noncomputable def c237tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755874525) c237tlrl c237tlrr
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73015937) c237tll c237tlr
noncomputable def c237trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a6e004934ae9b80124d22a6f28b534ae9bca2d4d272af28b5348a9bb62d4d2ba6ed8b534ae9b9a2d4d2000b28b5228a9b9a2d4d272ae68b5349cabb62d4d2
noncomputable def c237trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d316c5cdd2e545b173753940345cdc054c5b17374dd316c5cdd37480d173755d20345cdd4e5000091b01520000c0d2e5000091b01520345cdd2e500d1737
noncomputable def c237trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970182104274) c237trll c237trlr
noncomputable def c237trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c68b551ca97362d547729c001951ca971a2d547ba5c68b551d4e502517372a5c001951d574825173701520945cdd37482517374b940945cdee970006547
noncomputable def c237trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12e5000094b5394000252dca700125474dd2000252d574800094b729d28b551ca970012547729cd8b551ca974a2d547ba5d28b551ee970012547
noncomputable def c237trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3201686492487) c237trrl c237trrr
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435934332727) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727897226) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a316c4068ca2d6c5a68b40030000), (unpackWindows 13 3 5 0x3957ba6e54ddca75d2e2a5ca7292e52ae94dd202a40028000), c237t⟩
theorem c237tlll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlll.values = true := by
  decide +kernel
theorem c237tllr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tllr.values = true := by
  decide +kernel
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936556708) c237tlll c237tllr (by decide +kernel) c237tlll_closed c237tllr_closed
theorem c237tlrl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlrl.values = true := by
  decide +kernel
theorem c237tlrr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlrr.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755874525) c237tlrl c237tlrr (by decide +kernel) c237tlrl_closed c237tlrr_closed
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73015937) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trll.values = true := by
  decide +kernel
theorem c237trlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trlr.values = true := by
  decide +kernel
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970182104274) c237trll c237trlr (by decide +kernel) c237trll_closed c237trlr_closed
theorem c237trrl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trrl.values = true := by
  decide +kernel
theorem c237trrr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trrr.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3201686492487) c237trrl c237trrr (by decide +kernel) c237trrl_closed c237trrr_closed
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435934332727) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727897226) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 8066373547
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc40fd30c8f3c00003c030f0031
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc33fcbc03fc0ffc3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 11906373547
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80fd30c8f323cf003100003c030f0331
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fff0c00ff00ff03f30cc0f
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 14466373547
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f31fcff03ffcffff3f03cfc3f00fc00000003c00c0f033fc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ff23c00cf0ff3fff430323c3f4f3fd03ff433f2
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 18306373547
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7adf2adeab0a978012aac7ade004aab0a97cab7aac000a001a290002cab78a4000000004000001a2d100000178b4400002deb78a4
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54d6f5bbd01520956ef52f58255bbd5bd60956ef400000d16957adf7adeab0000000228100011688a0400056f1695
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727962057388) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9780065c74bd6000246c05480d17b701535bc5edc002de2d48a5bd75bd6ef4002800048a000a68b52280548000303
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5d6f57df4bd60955f7d6f582557df4bd75bd5f7deb7cab75d72a5f7add71d6f5800094b7ade004975deb7deb75d7
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727941084615) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302942669757) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17ade55bd6f504aa004ab7880d1bc5a68b40030000), (unpackWindows 7 3 5 0xf5bca97adeb4bd602a40028000), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727962057388) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727941084615) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302942669757) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20866373547
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcff230c8cf2f00c0fd00c433133f00000f00c3c3ff03fd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 24706373547
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff203f4c323cc8f3c00c43c0000030030f0331
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 389581547
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c4c31f0c7cf1cff3c3cc3f303c000300030f0031
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 392781547
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03f4ff10fc73f1ffc703133c7c3c0000c3c00c7cf1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef00fccef038cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 395981547
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f130f3c3c000003cc0f0031
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc40fd
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e003b00e303b0323ff7ffd00c8c32
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f3bfce300c3cec338ccef33b3ce
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 424781547
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffefff43fd3ff4c3233f7c3d03f40310000c3c0fc7cfd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 427981547
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f40310000c3cf0f03f1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefffbc3efff4c32f0c8cfe
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 2946389547
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0cbc03d003f7c0fd000c7c03100000303ccc0f0c03d
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cffc33cf0033c03ff00f00fc8f3f2cc3c8f0f2fc3cbf3f2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 9346389547
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833d03f40310000c3c3cf003d
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3ff0303c83f2f00fcc3
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 11906389547
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccffc0c003f00fcc33cc80fd30c8f3c0000c3c00c43f2
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22146389547
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f2f00ccff03f43fd0000c3c00c4c32
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 24706389547
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80fd30c8f3c000030030f0031
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f00ff03f30ffc3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 386397547
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ff0ff033ccbc03f30c03103f4c3c00003003cf0c32
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 11909445567
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0ce000fc0300c4c32000003c30f00f2
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 24709445567
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323cf003130c8c3c000030000f033c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cc3f3cffcc3033bc03fc0c3c3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 392653567
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce00c400030f000d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 392661567
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce00c400030f000d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 392677567
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0ce000c00d0000c3c00c4c32
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 392693567
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce00c400030f000d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 392701567
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce00c400030f000d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 392717567
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0ce000c00d0000c3c00c4c32
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 392733567
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203380310000c0030f003d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 392741567
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03333bcce0338c32f0cb0ce00f703130c7c3c0000c3c00c703d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 392749567
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce00c400030f003d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 392781567
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc0330c8c0e03380f1c3c40310000c3cc0c403d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 392797567
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcc3f00cf32033bf030cf403100f4c3c00003003cf0c32
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11915845567
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300c0ce000fc0303c803230c8c3c000003c00c400e
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 24715845567
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e0fc800e3cc8c320cc80f200c433c3cf003c000030030f0032
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfffc330fc0ff0f0ccc3f30cf03300fc03fc0cfc3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 5519045567
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc320000c3c00c40ce
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 8079045567
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf033bc0300c400030f0c32
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 9359045567
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf033bc0300c400030f0c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 10639045567
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300c0ce000fc0303c803230c8c3c000003c00c400e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 11919045567
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc320000c3c00c40ce
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 20879045567
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80310cc4c3230f0cfc00000c00f00ffc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffc03f03383cef00fc3f
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 24719045567
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030fc03fc0fcc33cc803130c8c3c00003003cf00ce
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 405445567
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf32033bc033cf0031000030030f0c32
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2968645567
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc4003100000303ccc0f3c031
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0033c03c00cecc0c830f2fc3cbc0ce
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 4248645567
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f3c00cf00f00338f0f2fc3cb30030c0c80331f00c8303c00003c03c000c430f2
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 8088645567
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c80cef00c3310000c3c00c4c32
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 11928645567
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003cc3233c80310000c3c0cc40ce
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 20888645567
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0f38ff2033bc0330c80310cc4cfc0000c3c3ff0cf2
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 24728645567
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20338c323cc8cf23cf0031000030030f0331
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 2971845567
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c733c3cf3f3c30f3c3c000003cc0f033c
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3323ccbf3230cbc32c3c4032c0c8332
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b30e3c3bf0e303bc0ef3c800ec03830e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcc3303fc0f3c0ff03f338c03f00ccc3
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 11931845567
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c83323cc8f3c0000c3c0cf0031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303ccc3000fc03fc0fcc3
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15771845567
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000003c30f033c
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3203cbc32f3c403230c8332
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030338ccef338f0e303bc0e0c3bf0e
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc33c0ff03330cc3f
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 24731845567
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f320cf0f3c000030030f0031
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ff30c3c3f00ff03330cfc3
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 415045567
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30c0cef00c30300c4c320000c3c3cf0f32
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 421445567
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3fbc0300c400030f0c32
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 424653567
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfef0cbc0d30c80fef0c403130c4c3c0003000f0f0c0d
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 424661567
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c80fec3fb0310000c3c00c4c0d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 424677567
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cc3203f800300c400d0000c0030f0c0d
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 424701567
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203f800d0000c3c00c4c0d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 424709567
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037c3130340310000c3cf0f0c31
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3ef0c803e30f80fe
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 424733567
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203f80310003c0030f0c3d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 424741567
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fe30cbc3233fbc3130f7c3c0000c3c00c7c3d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 424749567
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0c80fe33f8c3df0f7c3c0000c3c00c4c32
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 424757567
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe00c400030f0c3d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 424781567
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f43f10000c3c00c4c3d
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfe3ff8c320ff4ffdfff40fe
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 424789567
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe00c400030f0c3d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 427845567
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0f80fe33f8c32f0cbc3c0000c3c00c4c3e
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 11951045567
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000fc03003cc320000c3c00c40fe
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 24751045567
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0c0fe30c8f323cf00000c00c3c00c7c03
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1717445567
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cc3f303c00030000f00c3c
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c833130c8c313ff3ffc00c7c31
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c304tll c304tlr
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffffbc03333c3fe33fbcfeffcbcf20fc8ff203f8ffe
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 5557445567
noncomputable def c305tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6f27b5e920abc9ed7a482aed7b5e90002c9ed7a42a6f27b5e90002b5ed7a42a6ed7b5e9000035ed1000000000040000019ed100000a0019e92e9bb5ed7a4
noncomputable def c305tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a0004a8a0000000228182a127b68a0a980012a28ba60004a8a20a835eda282a6127b68a0a9835eda28ba6e0049e920ab80127a4ba60d7b68a2e9849eda28
noncomputable def c305tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936556452) c305tlll c305tllr
noncomputable def c305tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000122800299ed48a55d20952f053050254bc154140952f055053db4bc101520952f05574bdb4bc10152f6d2f05374bdb4bc14c14f6d2f053748254bc1
noncomputable def c305tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9bc9ed4d2ba6f27b5348a9bb5ed4d2ba6ed7b534a0abb5ed4d22a6e67b534ae9b99ed4d2000b27b522800000cf6960000f6bda5a0ab99ed4d2
noncomputable def c305tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727635082) c305tlrl c305tlrr
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64627329) c305tll c305tlr
noncomputable def c305trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d2093db79305024f6de5414f6bdb78054824f6de4dd2093db79374bdaf6de55d2f6bdb7a0ab80124d22a6e004934ae9b80124d20152f6bdb793053daf6de
noncomputable def c305trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d2f6be0dd3053daf8375414033e0dc054bdaf8374dd2f6be0dd37480cf83755d2033e0dd505000091b01520000c0d305000091b0152033e0dd30500cf837
noncomputable def c305trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444453611230) c305trll c305trlr
noncomputable def c305trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a067b54fca9835ed53f82a000194fca9819ed53fba6067b54fd505024f8372a6000194fd574824f8370152093e0dd374824f8374c14093e0dee98000653f
noncomputable def c305trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1305000094b5414000252e0a8001253f4dd2000252d574800094b82a127b54fca98001253f82a0d7b54fca9849ed53fba6127b54fee98001253f
noncomputable def c305trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3201954665791) c305trrl c305trrr
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444515870775) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245137454290) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12049ef6bc067c9ed6bda67b40030000), (unpackWindows 13 3 5 0x4157ba6e54de0a85d302a60a8293052ae94dd202a40028000), c305t⟩
theorem c305tlll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlll.values = true := by
  decide +kernel
theorem c305tllr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tllr.values = true := by
  decide +kernel
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936556452) c305tlll c305tllr (by decide +kernel) c305tlll_closed c305tllr_closed
theorem c305tlrl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlrl.values = true := by
  decide +kernel
theorem c305tlrr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlrr.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727635082) c305tlrl c305tlrr (by decide +kernel) c305tlrl_closed c305tlrr_closed
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64627329) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trll.values = true := by
  decide +kernel
theorem c305trlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trlr.values = true := by
  decide +kernel
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444453611230) c305trll c305trlr (by decide +kernel) c305trll_closed c305trlr_closed
theorem c305trrl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trrl.values = true := by
  decide +kernel
theorem c305trrr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trrr.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3201954665791) c305trrl c305trrr (by decide +kernel) c305trrl_closed c305trrr_closed
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444515870775) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245137454290) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 8117445567
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc4c323cc8f3c00003c030f0031
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc303fbc03fc0ffc3
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 10677445567
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8f320cc4c3233c8f3c03f03c000000c030f0031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff03f30c0fe0cf8f3ef00ffc3
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 11957445567
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff203f8c323cc8cf23cf003100003c030f0331
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fff0c00ff00ff03f30cc0f
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 14517445567
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f31fcff03ffcffff3f03cfc3f00fc00000003c00c0f033fc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcfffe3c00cf0ff3c3f8f3fe0cfc83ff2003f80ffe
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 17077445567
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf20cc7ffc00c4c320ff0cfcf3f0c3c00003c0f0f0ffc
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc03f0ffcff3ffbcfe0ff80fe3fcbc3e33fbffe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 18357445567
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f200c433130c83fc3ff0c3c00003c0f0f3ffc
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe03f8cfe0ffbc03
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 20917445567
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3fe3fc80fef00cc3200c433133f00000f00c3c3ff0cf2
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 23477445567
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c3233c83f20ff003100003c030f0331
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc0333f83fe3ffbc3f
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 24757445567
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc80fe30c8f3233c8f3c00c43c0000030030f0331
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 440661567
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef00c3cd30c80fe0fc400d0000c3c00c40cd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 440669567
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c80fe33f83f10000c3c00c43cd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 440693567
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ff03f30cffe03f8cfef00cc320fc43cd3cf00000c00c3c00c4f32
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 440717567
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ff03f30fc0333f8ffe0c0cf320f34c3200c400030f0f3c0fc40fe
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 440733567
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef00ccfe30c80fe0ff80310fc4cfc0000c3c3ff03fd
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 440741567
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f40310000c3cf0f3c31
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc323ff7ffd30c80fe
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 440749567
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c80fe33f83f10000c3c00c43fd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 440781567
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fe33f8ffe0fc43fd0000c3c00c4c32
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 440797567
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83f10ff4f3c000030030f0031
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc0303f8cfe3ffbf03
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 5563845567
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c7c3c000300030f0031
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c324tll c324tlr
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00ff00c00ffff83fecff8ffe000c0cf
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11963845567
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccffc0c003f00fcc30fc8c323cc8f3c0000c3c00c40fe
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14523845567
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffff00ccff0ff80fe33f8ffe30cbffc00c7c3c0000c3cf3f03f2
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 24763845567
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c323cc8f3c000030030f0031
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f00ff03f30ffc3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 447045567
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ff0ff0303fbc03f30c03130c8c3c00003003cf0f32
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1666245587
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cffc0cf32f00c0c300c433c3cf003c000030030f0c32
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 2946253587
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc0300c400030f000d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 2946261587
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc0300c400030f000d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 2946269587
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x22818332e022b2e400020c00008ae4cba0c00008ae400005022baaac8333f022baaac0000000000100665d700008a9c0000500008aac00000022b2e40
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x50000058a00010022ba65583330022ba655665d70000038200010000086558332e00000ba1041994565cfb9cc1994565cfb9665d000008655
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1164296833) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x115817000ab000004030419900000403741990000040300005022b25f28333f022b25f2cba0c00000ca20020c00115cea6660c00115ceacbae700000403
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcc1994575587fcc199000087578332e0011585f041994575587f667eb00115d4b0001000115933665d000115933000ab00115d4b0419900008757
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1165318167) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2250562866338) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x22ba00115022b20000800000), (unpackWindows 13 4 5 0x8333fcc19904199665d783330665d0000108332e6660ccba0c0020c0000500000), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 3) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 3) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 3) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1164296833) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 3) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 3) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 3) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1165318167) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 3) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2250562866338) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 2946277587
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00c00d0000c3c00c4c32
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 2946293587
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc0300c400030f000d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 2946301587
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc0300c400030f000d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2946309587
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c400d0c34c3c000030000f0f3c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0c3f30cf033cc8c03f00ff03
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2946317587
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00c00d0000c3c00c4c32
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 2946333587
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc32f00c0310000c0030f003d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2946341587
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff00cc32f0c80cf00f703130c7c3c0000c3c00c703d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2946349587
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc0300c400030f003d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 2946357587
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3cf003100f4c3c000030000f033c
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf033cc8c03f00ff03
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 2946373587
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc7c03100cc4f3310c0f3303c0000000c0f03000031
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf00ffc03c00cf0c3cbf0f2c00f43032cc0c8f003
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 2946389587
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc3cbc03303c03d30c80310000c3cc0c40f2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2946397587
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cffc0cf32f00c0c30cf403100f4c3c00003003cf0c32
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 4229445587
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf003bc0300c400030f0c32
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 4232645587
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf003bc0300c400030f0c32
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4235845587
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x555868ea3519561a3a8d45558001a35195600068d4039468ea3500001a32c380001a8cb0e00029a368a40000000040000280068a4000ba8da2900e500068d4
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da8d95180e500d1ada65580002a680070006546001c68d9518002800048a03940002a6800000022815559a8ea3519566a3a8d400011960a055560000a9a
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61583108308) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11b45c5c00700d192b72aa0000c0eaca800030300000345c5d5564751aea65591d46ba955600d1aea000a68c9388002ea324e265580346ba80548000303
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1520346d2c054c751b4bab2a68e991dcaaea3a647ab2ba8e991dcaa8006647ab2a001991dcaac751d3372aa03474ceaca80d1d33ab2b1d474cdcaa9a3a647
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953831211) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61546502874) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x351d1a3ad46c68db5191a328ea203440030000), (unpackWindows 8 3 5 0xab2ae55400732ac555807280028000), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61583108308) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953831211) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61546502874) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 4239045587
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00cc320000c3c00c400e
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 4245445587
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf003bc0300c400030f0c32
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 4248645587
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf003bc0300c400030f0c32
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 4251845587
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403230c8c3c000030000f0f3c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0c3f30cf030c38c03f00ff03
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4255045587
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00cc320000c3c00c400e
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 4264645587
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff00c03ec0f80cf30cb03130c7c3c0000c3c00c7c32
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4267845587
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00fbc0300c400030f0c32
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4271045587
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323cf003130c8c3c000030000f033c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf030cf8c03f00ff03
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4277445587
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa991a388d4655988e23519561a388d49558001a350a9900068d4955868e235000000cbb3800011c2ece00029a388a40000000040000280068a4000b88e229195600068d4
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d88e171800280cb4da2a640002a6800700065c6001c68e1718002800048a65580002a6800019762812a6588e23500000002281000185d8a065560000a9a
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2565809080532) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54800692f015268e24bc00000d1717ab2a0000c0d32a800030300011c45c5e5564711ae22a651c46b88a9900d1ae265580346b8a55600d1ae265591c46b880548000303
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152034712c054c711c4b4caa68e191eacae2386474cab88e191eaca80066474caa001991eacac711c33ab2a03470cd32a80d1c334cab1c470ceaca9a38647
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22785788207) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745583834) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc47068e238880d18e16032c0030000), (unpackWindows 8 3 5 0x4cab5654a994aac655802a40028000), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2565809080532) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22785788207) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745583834) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4283845587
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c00cf0c33c0ccf0303c000000300300f3303c
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e303c80cf2333c83332030c4c0320c0c800f2
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3cc30cf0c30330cf00300cfb033ecc00c30c3
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333c330f3f30c300fcc03f330f
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4287045587
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cffc0c33ef00c0c33cc803130c8c3c00003003cf003e
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 5506245587
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03003cc320000c3c00c4003
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 8066245587
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf32f00ff033cf0031000030030f0c32
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 9346261587
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300dcc034f3310ccc73331fccc4c031f00c7303c00000303c000c40331
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3c03ff00f0033cf0f2fc3cb3032fc03430320c3c8f003
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 10626245587
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330fcc3fc0cf32f00c0c330c8f3c00c4c3c00003000cf0332
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 11906245587
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033fc030c0ff0300c4c320000c3c3cf0f32
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 14466245587
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff00c400030f0c32
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 15746253587
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0cbc0d30cbc03f0c403130c4c3c0003000f0f0c0d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15746261587
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cbc0303ff0310000c3c00c4c0d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 15746277587
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0303fcc32000f00300c400d0000c0030f0c0d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 15746293587
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030fcc3f00cc323ccbf033034f3c00c403c000030030f0f0d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15746301587
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32f00c00d0000c3c00c4c0d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 15746317587
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037c3130340310000c3cf0f0c31
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0cbc0300ffc3f
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 15746333587
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32f00c0310003c0030f0c3d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15746341587
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330cbc3203ffc3130f7c3c0000c3c00c7c3d
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 15746349587
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cbc0303fcc3df0f7c3c0000c3c00c4c32
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 15746357587
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cbc0300c400030f0c3d
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 15746373587
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c3ff0ff033ccbc03f30cf3d00c4c3d3cf00000c00c3c03f0c32
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 15746397587
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cbc0300c400030f0c3d
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 17029445587
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff03bc32303bc03f0c403130c4c3c0003000f0f0c32
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 17032645587
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff303bc0303ff0310000c3c00c4c32
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 17035845587
noncomputable def c379tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3303c3c0f3c03c000000300300f0303c
noncomputable def c379tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c7f33c000c7333c30cf3c33c0ccf0f33c
noncomputable def c379tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c379tlll c379tllr
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c038300ecc038fcf2333cbccf2ff3c8f0f2303cbc0f2fc0cbc0320c0c8f0320cccbf0f2
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c379tll c379tlr
noncomputable def c379trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30cf003fc00ff30e0cc3b330e3cc3b3003
noncomputable def c379trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcfcc3ff30c3cc33c30ff0c30330f3cc3
noncomputable def c379trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c379trll c379trlr
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3ff3cff3f3ffccff033fcccff0f3fcf0ff0c3ff30ff303ff333ffccfc00fff03fff0ff
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c379t⟩
theorem c379tlll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlll.values = true := by
  decide +kernel
theorem c379tllr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tllr.values = true := by
  decide +kernel
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c379tlll c379tllr (by decide +kernel) c379tlll_closed c379tllr_closed
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trll.values = true := by
  decide +kernel
theorem c379trlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trlr.values = true := by
  decide +kernel
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c379trll c379trlr (by decide +kernel) c379trll_closed c379trlr_closed
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 17045445587
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030fcc3f00cc0e3c3bf0330c8f3c00c403c000030030f0f32
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
