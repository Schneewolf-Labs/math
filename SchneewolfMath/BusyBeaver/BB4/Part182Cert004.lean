import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c560M : Machine 4 := unpackMachine4 10558733217
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcf7e000df24003800beb1cf7e05b25173dfad6c945efe405af6c3bf92d6bdb000000000603bf90000180efe4002f6c00000003281
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4596ca2000a000163bbf7800058e00000ab227800c82aced9cf7eb5edf273df80009550032c8b3b64000016c382
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3564690192329) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19ead6c8feefde05ad7bbbf7ad6b5ee067a05b23f8000322c8e601fa0002ab819ead91fb2067a0057ecbbf7800b5ee
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380156770010c8b2d1c00402acb470032b6459df3df816b63f0001564500c000000b617cf7e002d8ff3dfad6b63f
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72946691) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89746594) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xaad910558c8b16b6016c5ad605ac0058000), (unpackWindows 5 3 5 0x67bf067a00640038000), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3564690192329) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72946691) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89746594) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 10686725217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3e0cf8f3e030c33230f80f100c033033c7c3e
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 10750733217
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1f3fc00331003c7ccf0000c3c030f03c3c3f0
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf23fc3403320c3c8f00d0f3c4f3f13ffc4f30d
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfe0fcf8ff3efc3f8333e3c0fbf03e00cf8f33e
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0333c3ccf3cf3c30cfffff80cc30033cf0cf
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 10814725217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf3cfbf3e030cc3ef0f8cf100c00f10cc833e
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 10878725217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf0c0ff3e000c0c30cf8c3ef0f8cf100c00f10cc8f3e
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 11006725237
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10cc8f0c03c4cf1c3c33f000c3030ccc0c0c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccffcfbcfef0f833e3cfbffe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 11006725257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f8f03e0ccc8fcf100cc8303e333c430f13c3c400f1000c0330c303c43cf1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33cfccf0333c30cf3c33ccccf0033ff33e033cf333e00cf8333e3ccf8c0cf
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 11006725337
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf3cfbc3e0cfbf3e0cc80f133c4c0c00c000c3c30c3e
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 11006725377
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf3cfbc3e0cfbf3e00f8cf10cc8f0c00c0c0c03c4c3e
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 11006725397
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf96d5d5cb9000e002f2e4f96d5d1cb93e5a00572e4004baae94400000000600004ba2e94400120aba5100000003281
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f20aba2d800002ae89e01f20002ab8002800058e000f574b364000016e3820000e958e080003a2e89e
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012739289) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb72eabab5b2dc8000ad6cb720abab5807c82ae6cacb720abab1b2dcbaaeac601f2e8b9b2807cbaae6ca
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e5b5755d9c00380157673e5a0055d9c00055d2b270001574520c000000b7170001174ac9c003d5d1767
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73208963) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33481746614) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aea8015aba5174aae8baae055ce8b80058000), (unpackWindows 4 3 5 0x1f27cb40038000), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012739289) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73208963) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33481746614) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 11006725457
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03efc0f8fcf100cc8303e0c3c4f0f1000c0333c003c43cf1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33cf0cf0333c3ccf033cc00cf0ccf8f33efccf830cf
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 11006725537
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0fc4ff10cc80fc03c4c3c00c03f03cf0cf1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0f3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 11006725577
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8cf13fc433233f0ffc00c0c3c3cf00f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c0f30fcc0cff3f83fe3cfbf3e03fbffe
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 11006725597
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80f330f8cf10cc8f3c00c0c3c03c7c3e
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 11070733217
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0cc8cf13fc4c0dc3c33f000c3030ccc00f1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccffcfbcfef0f833e3cfbffe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 11134725217
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf3cfbf3e03ccc3ef0f8cf100c00f10cc833e
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 11198725217
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c3c0cf03ccf3efcf8c0ff0f803e30f8cf100c00f10cc833e
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 11326725217
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf833230fbc3e33c43f100c03f003c4ff1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3ffbffefcf8cfef3f80f3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11390725217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833e0fc4ff100c00f133c4332
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3fffe33fbcfe3ff80f3
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 11518725217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f8ff100c00f133c4332
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c0f3fcfbcfefff83f3
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 10366885257
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c833200c433100c000c0c300f1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cf8f3ef3c8c3ef0fbf3e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 10366885337
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f833233c830c00c000c03c7c3e
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 10366885457
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cf1f0c833230c4f3100c003c0cf00f1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cf8f3ef3c8c3ef0fbf3e
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 10366885537
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f833233c8ff20cf00f100c00f000f03f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 10430893217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c3e0c3433233c80f10fc40f000c03300fc000d
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 10430933217
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f833233c800d00c00f10c37c3e
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 10431013217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f833233c8ff20fc403d00c00f003c433d
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 10686885217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3e0cf8f3e030ccf230f80f100c03300ccbc3e
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 10750885217
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3e0cf8f3e030ccf230f80f100c03310ccbc3e
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 11006885257
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32f0cb0f130c8332ccc7f0cc0c7c0c00c0c0c3c300f1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff3cf0f333cc0cffcfb33e3cfbc3ef3c8c3e0cf80f3
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 11006885337
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf3cfbc3e0cfbf3e33c80f10cc8c0c00c000c3c30c3e
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 11006885457
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbcf1f0c8332f0c7f3100c0c3c3cf00f1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf0cf8f3ef3c8c3ef0fbf3e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 11006885537
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0cc8cf23fc80fc03c4c3c00c03f03cf03f1
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0f3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 11070893217
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf23fc4c0d3c373f003c733000c3030c3c0cf1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe03cc0cf3cfbf3e30fbc3e0cfbcfe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 11326885217
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8ff230fbc3e0fc433200c03f003c4cf2
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3ffbffefcf8cfef3f80f3
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 11390885217
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833e0cc8cf200c00f10fc4ff2
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3fffe33fbcfe3ff80f3
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 10367045257
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1c03c70031003c4f0f130c30030cc0c30c00c000c3c030f0033c30c
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cf8c33efc0fbf3320c0f8033eccccbc3320cccb03320c0c8033230cc8f332
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf330c3cc3c330ff0c30330cccc3cc30cf0030c30cf33e0ccfb333efccf8f0c3
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0f33ccccff333f3ccf0333cf0cffc33c00cf3f30ffcc3c033f0ccf
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 10367045457
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c430f1cc0c400f1cc3c4033c30cf0c03c000c3c030f00f3c33c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf8c33e0c0f8f03efc0fb33323ccc80332cf3c4f0320cccbf332
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30cfcc3fc30c0cc30f30ff0030c30cf33e0ccfb333efccf8f0c3
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccff333c3ccfcf33ff0cf0333f30cf0033c30cf3c33ccccf
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261315) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261315) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 10431053217
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33ccc3fcc8c3ef30c332cccb0f100c00f1c034f32
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 10431093217
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c0cf0cc8c3e3cfb00dcc3433000c0c3003c40cd
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 10431173217
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3033cffe0cc8c3e33f8cc3
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 10687045257
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f8cc303c40300c30332
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 10687045457
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf330c0cffcf833e3cf80c330f8cf10cc833c00c033003c7c3e
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 10687045477
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8cc3f03c33200c033c03c4cf2
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 11007045237
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1ff303cccf330ccfc300ccf3300f1
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffe33f8f3efcfbcfe0cf8c3ef0f8f320ccb332fccb33e
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3033fcf3c3cccf33fcf0cf
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 11007045337
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8c3e33cfc0c00c000c30300f1
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 11007045377
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f8cf303c4030f030332
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 11007045537
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cffe0cc8c3e33f8cf3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 11007045577
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3ccf333f8ffe3fcc0f10ccbcfc00c3c3cfff0c3e
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 11007045597
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf03cc33e3cf8cf30ccbf3c03c7c3c00c0c3c3cf0c3e
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 11071053217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3403323c034f3f13ffc4f30d003c7c3f0f3fc3c0f0000c3c030f33c0f0f1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c3cf30033c0ccfffffbfcfefcff83f3efc0f8333efc3f830f3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 11327045357
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f33ccff3fc3cc3e33c8ff203c40300f303310cc8f3e
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10367845257
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f130c803100c000c0c30331
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff80c3033cf3e33c8ff230f8cfe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 10367845457
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23fc7c320cc8f3103c433c00c003c30c4cf1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe030c0cf3cfbf3e30fbc3e0cfbcfe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 10431853217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033ccfe30f8f3e3ff830d0fc400d0fc00300cc00f003c4332
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 11007845257
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7031ccc4f0c00c0c0cf033f0c
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbf3233cb332cfc4c320cc8f32
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c615tll c615tlr
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3fccf0f3f0cff3cc0cf333f0f33ff80f3fcf833eccf8f3e33f8cf3
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 11007845457
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffc8332ffc7c32fccbf3103c4f3c00c0c3cf0c7cf1
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fcfefff8f3ef0f833efcf80f3
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 11071853217
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0cc8cf13fc4c0dc3c33f000c3030ccc00f1
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccffcfbcfef0f833e3cfbffe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 11708805217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x303033c03003c4c3e
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 11773133217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f8303003403003c40c2
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 11773173217
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f8303003403003c40c2
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 11773253217
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c303033ccfe0f08c3e3ff83fd00f40fd03c403003c03f00fc40c2
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 11774565337
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e0c0c0f100c000c30300f2
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 11774565377
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8303030c0f200c0c0c03c403e
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 11774565537
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c303033ccfe03c83f230f8ffe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 11774565577
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f83030f0c0f200c0c3c03c4c3e
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 11774565597
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403030f00f2
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 11774733217
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c30cf00c0cf03e0300c030f003c8300d00cc800f1000c0c0300c3c4303e
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 12028965217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080f133c4ff1c3c33f000c3030ccc0031
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3030c3c0cff3fbffef0f8f3efcf8003
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 12029133217
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3302033c4ccf10303400f1000c00330030c4c0f1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333c0303cc0f8333ecccf83303
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 12029173217
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc0cf00c0c3c3ecf0f833030c0f80c0d0cc0800f1000c00c31303c7303e
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 12029253217
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fb303e030f433020fc08c0f100fc40c31000c000f0003c4c3f1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30f3c3f030033cc0cf00c0c3303cf0f830fecc3f80f03
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0x3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 12029765457
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f0080f13cc7f31f3c4c31fcf0031f0f003000f0c3c3cf3c31
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f000c3033cfbcc230fbc3efcf8c0f
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 12030581217
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc31c00c40c31c30c7f0f0000c0f0303c3c00031
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc03c7000d30037fc310f0c73c313f0c400f1
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33332fcf3430320cccb33cd0c33730cd0cf34f3cd
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033fc3030033f0303fccc8303e00c0cc303
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 12030597217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c800d3334fcdf3c003100c3c30fcc00f1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00fcc3c0cf300c30330f8f3e000cf03
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 12030621217
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e0c0cf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 12030637217
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333403103c7cf000c3c30fcc3ff0
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3030c3cf3e30c8f3230f8003
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 12030661217
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c0f80303fc0cbf0fd0cff43332fc0f40c31003c4f0f0000c3f030fc0c4f0fd
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 12030669217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f133f4ffdf3c3ff000c3c30fcc0031
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3030c3c0cff3fbffef0f8f3efcf8003
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 12030677217
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8cfd3ff4c32f3c003100c3c30fcc00f1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3c0cf003cc0f3cf80030c0fc0f
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 12030701217
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc4cfdf3c3ff000c3c30fcc0031
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff8303033cf3e30c8f3230f8cfe
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 12030717217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c303033cc3e30c8f323cf8cfd00c40f1f3c0030f0c3f30ffc0ffd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 12030725217
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ceaf5326a633ab14c9a9aceac5326a4058bd4c9a90000c518a0405880099a900000000600000000328100009518a04058b14c9a9
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d6607aaac8b19a98aab29d66a62aac8b1981eaab2000a04aa268002a98a89a8cea003e6a6b3a800f9a9000a0001238b1980007a6
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970705250729) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaceac53153c00281ea6470162c53153e33ab14c54f0000c53145c0003d4c517000004a8c0c000298a3030000002545c002a98a647
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275981ea6572c66a62995e759a98a6572c6607a995e33a800f54f8ceaf53153eb3abd4c54f0162003d53eb3a800f54f
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23820813647) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084567998) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ef5318a601ea531404a80048000), (unpackWindows 7 3 5 0x159d633aceb32c6602c40028000), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970705250729) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23820813647) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084567998) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 12030885217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbf32f3c8c3e30cbc3200c003103c4f32
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0ffc3c0cf303fc0f000c303003c30f
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 12093133217
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x674aeedc9000060016eda101b7c00000a2d000065ba4ddc936f945b96ecc8000000000018036f940000018036f940016ecc80000000003281
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x50000058e00000749b23020000095dd230201b7c72dd2a5d01b7c02dd98d101b7c72dd98d101b7c02dd2a5d0000002dc8302
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30219389909201) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x16e40336f915b96e5e60000602dd26ee0000672dd26ee000db5ba57e3a000db02dd2bb6000db72dd2bb6000db0000be3a36f910016e5e6
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdb5b96e973000065ba5776f000db0016e97301b7c02dcb747000005ba4d91b0000074aee91b01b7c0000b74701b7c72dcb747
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 46871) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 967093491074446) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x5ba5772dd202dd274aee5b96e0016e5ba4d72dcb02dcb0000b00000), (unpackWindows 4 4 5 0x1b7c000db0000600000), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 3) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 3) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 3) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30219389909201) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 3) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 3) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 3) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 46871) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 3) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 967093491074446) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 12093173217
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70310cc7331ccc0f3000c0c300cc0031
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b302c334002c03730d0337002
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cf3efcf8003f0f833e00fb03e30fb33e
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f30f033f0cfc30ccc3cc0cf03030c30f
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 12093253217
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f10cc7331c3c4ff000c43f000c0cf0cfc3031
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc23008302cc0b3fd000b0fdc0f733d0ff7002
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300fffef3f8ffe000f33e3cf8c3e00fb03e0cf8cfe
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcf033f0cf0f3ccc30c3c0c3cc0cf03c30f30f
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 12094581217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030c8303e00c0c030d000c03330003c40ccd
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 12094661217
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xecd75000002819afbf00017db85966b00000281a966b0000028100007001aeca000000000001809aca7000001805d4a70000018000007bba10ca0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x26b05dd0ec1000007421999d0026b0000deb99aea50000399d9acb30000058d5d4b30000058d2cd650000399d00000035d999d
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x742083829aea50000038200000035c838204d7d002fb9fd00013001ae5e500013bba105e59afb3000175ed2cd6500000382
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x26b0001777700013002ee82f0000005dd084f00000bba1040304d7d00000bb604d7d002eefc200000001ae403000000000d717
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474838158) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1678314305489629) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x17bba1005dd0002ee001ae0000d00000), (unpackWindows 13 4 5 0x4d7decd759afb35d4b39acb3000135f66ba966b5966b0026b9aea52cd6500000), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 3) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 3) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 3) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 3) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 3) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 3) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474838158) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 3) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1678314305489629) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 12094733217
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3df706432c779dc190cb13df6b6432c4f7d800bcb1de76002f2c779dad90cb1000f5642e84003ad90ba1000f0642e84000000328100000000602fb90000180000e05b2e84f7d800092d
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbef205b370b3bc816cdc201ee002f6cafbc8000aaecef20002ab807b816cdc2000a00016380002d883820000c820e0b79d8015cb1de7756432c4f7d8015cb13df6000df26fb7800058e
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064570522801) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb64197c003c19065f0000c83207c00041904030000002d85cf7d800b63fcef20002b5b3bc82acdc2bef20002b5807b82acdc2bef2c83370b3bcb20cdc2bef20ab3708000016c403
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fbc82ac86fcef20ab21bf3bcb20c86f01eec8321befbcb20c86f01ee0ab21bcf7d8015667de76005599cf7dd5906673df7064199f79dc190667de77564199c07b816c86f
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029244511) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33204260290) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15ab2106416c802ac641805b00058000), (unpackWindows 7 3 5 0x1bcecf7de779bef203dc0038000), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064570522801) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029244511) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33204260290) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 12284813257
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f34c3e0ccc0f100c0cf0033000d
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 12284813457
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003f000f10c3c430f0000c0c0300ccc0033c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c030f0033c0c3300f34303e3c0f80333
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 12284813477
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e0ccc0f100c0cf003f03cd
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 12284981217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33430f100034030d0c3c00031000c0c0300ccc000f1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ccc030f0033cf03e00f3430020c0f80c33
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 12285301217
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d03370cd00c40f100c0cf0f3c30f1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf3008c3e3f34002c008333
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 12285461217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f100340cdf3c003100c0c3033c00f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf30fb033cf34fcd3008333
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 12286581217
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df3c003100c3c3033c00f1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf30c8c3e0f373cd3f34333
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 12287061217
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc33403103c4cf000c3c30f3c30f1
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccccf33fcccc3ef0cffcdcf34fcd30c8333
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 12287101217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80f103343cd33c0ff000c0c303cc0331
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cf0ffc3c0cf003cc0f3cf80330ccfc0f
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 12285189217
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cffe30f8cfe0ccc3f10f34ff000c0cf003c4302
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 12286789217
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc8cf13fc40cd33c0ff000c0c303cc00f1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3330c3c0cff3fbffef0f8f3efcf8033
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 12286949217
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80cd0f3433233c0ff000c0c303cc00f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3330c3c0cff3fbffef0f8f3efcf8033
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 12285061217
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32810012e843302eba80002815ef8e6bb2e17be01aecb85ef8d6bb2e0004b9d0cc05ef8e6b72e17be01adcb85ef8d6b72e0004800dcb800000000602a5300001805ef800372e17be35cdcb8
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaf6d7667c57528000302baf6d6e67c400bba105e5baf606e67c6ebdb9b99f1002e0035794175b5cedc105d6e7437040004219ba5000006e6e940003a19ba505d60002ad400bb9d05e5
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1602693904793) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3a104835ee6e6b9b9800001ae4835ee606b9b997b9b9ad6e65ee6d735b997b9b5ae6e65ee606b5b9aebdb5cee425ee60035b9aebdb5aee3aa9660001a3aebd81aee3abaf6e6bb8e97b9b5ad6e6
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d6d6b9dbc175b9ae76f0000e74217eebdb5cd74f05d6d73a15c0003a1085fbaf6d6b5d3d752800d74fbaf606b5d3c00bb5ce82f00000035c5eeba81ae717002ee7420beebdb9ad74f
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69272707) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7420e741ae739ae6b5c06b9ae6b9ad6b5a06b40068000), (unpackWindows 6 3 5 0x2ebd8017baea0bad7528000), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1602693904793) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69272707) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 12285381217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdf0c40f100c0cf0f3c30f1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3333ccff33f008c3efff4002c008333
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 12285541217
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f7c3103c4cf000c0c30f3c30f1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccccf33fcccc3ec0cfffdcff4ffdf008333
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 12286181217
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf008cfd0ff7f3df0f4f3d03f7cf1fcc40f133c003030c0f30f0c4c3d
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f00cc3333cfbcc230fbc3efcf8c0f
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 12286661217
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333033fc32f3f43fd30f80f1f0f4cf000c3c30f0c4cfd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 12287141217
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f83fdf0cbc3333f40f1f0f4cf000c3c30f0c7cfd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 12287781217
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7f3103c7cf133c0ff000c0c303cc3c31
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8ffdfff7c3233f7cfd3cf7f3d03f43fd
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333003cffefff8033fcf8cfe30fbc3e3cfbcfe
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cff03c30f3c3cccf
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 12284957457
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4ffc03c7c3d33c0ff000c0c303cc0cfc
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3f30c3c0cf3cf80330ff7ffd30f8333
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 12284957477
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30f8ffc03c40fd33c0ff000c0c303cc0cfc
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3f30c3c0cffff80333cfbf3ef3f8333
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 12348965257
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303e3c30bf0c2cc3c700f10c3c43002fccc43331cccc7c00c000c0c030c00c400f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfc033c30cff0c3c030fc0c3c00cfc0ccffc3300ccfcc33030cf0c333f0cfc333
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
