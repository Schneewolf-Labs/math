import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c565M : Machine 4 := unpackMachine4 4236893537
noncomputable def c565tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9d34ceac32ac8016aa87332005aaa1cccd933aa82ab364ceaa32acd933aa82ab2005aaa1ccccd33aa82ab334ceaa32accd33aa8000a001aaa00000000180000064cc6000004d33180000b34ceaa0002d933aa8
noncomputable def c565tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5502c99c4539899a67118e626699c4565499a671000026699c4015499a671199526699c4731c005aac0aa70016ab0ca9c005aac32a75933ab0731d34ceac0aa75933ab0731d64ceac000000c99c4
noncomputable def c565tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480883509936) c565tlll c565tllr
noncomputable def c565tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32a8d9334d4002364cd350aa8d9334d4caa334cd350008cd334d42aa334cd351cc8cd334d4caa264cd35000899334d42aa264cd3518e602c99c466540b267114e602c99c400220019351cc899334d4
noncomputable def c565tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x199502d5cb901540b572e559502d5cb9539899d72e55952675cb9665499d72e58e62675cb9000099d6254000266328100000356255cc880164d42aa200593532a880164d40000000ca040552675cb9
noncomputable def c565tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978060190932) c565tlrl c565tlrr
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483108817348) c565tll c565tlr
noncomputable def c565trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9c0019898002cd3350e000b64cd438002800050e53980b563958e602d58e5000a64cd43959502d58e5639899d639405502d58e5665499d63958e602d5cb9015499d639559526758e5539899d639599502d58e5
noncomputable def c565trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32ac9933556731c0059898aac99335562a9c005989b2a75933626731d64cd89b2a70016626731d34cd898aa74d33626ca9d34cd89b2a71933626731c0019898aa71933626731c64cd898aa75933626
noncomputable def c565trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480802584102) c565trll c565trlr
noncomputable def c565trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x199500c974f01540325d3d59500c974f53980002c6dccc801655601540000c0d8e60000b1b2ab2005955b2acd933556733364cd559ccccd335562ab334cd55b2accd335562ab364cd55b2ac8016556
noncomputable def c565trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18e60000b5b66540002d6d4e60000b5b63980b25d3d99502c974f53980b25d3d5950000b5b01540b25d3d4e6266974f639899a5d3d595266974f63980325d3c055266974f665499a5d3d59502c974f
noncomputable def c565trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436130514767) c565trrl c565trrr
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1979066824022) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436132662457) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16b26734ccc9982c94cd203240030000), (unpackWindows 13 3 5 0x3999cab25565cc7654e2a9cc7314e6332a565402a80028000), c565t⟩
theorem c565tlll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlll.values = true := by
  decide +kernel
theorem c565tllr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tllr.values = true := by
  decide +kernel
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480883509936) c565tlll c565tllr (by decide +kernel) c565tlll_closed c565tllr_closed
theorem c565tlrl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlrl.values = true := by
  decide +kernel
theorem c565tlrr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlrr.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978060190932) c565tlrl c565tlrr (by decide +kernel) c565tlrl_closed c565tlrr_closed
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483108817348) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trll.values = true := by
  decide +kernel
theorem c565trlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trlr.values = true := by
  decide +kernel
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480802584102) c565trll c565trlr (by decide +kernel) c565trll_closed c565trlr_closed
theorem c565trrl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trrl.values = true := by
  decide +kernel
theorem c565trrr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trrr.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436130514767) c565trrl c565trrr (by decide +kernel) c565trrl_closed c565trrr_closed
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1979066824022) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436132662457) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 15756893537
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00c0f333f003fc03ff03c0c003f0000c03030cc0c033f0
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fc3cff003fc30ff033fc0c3f330fc3c0f000fc303f0f0fc
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f7303d003f4c0fd3fff000f133ff03ffccfff00ff1
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc003303fcc3ff0c03833ce03ff4cffdcfff43fce
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17036893537
noncomputable def c567tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b1f34ceac0002d933aa82a9f34ceac00028006aa8000000006000001933180000134cc600002cd33aa8
noncomputable def c567tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab264cd35000880064d4002264cd35000000c99c47b1f64ceac0aa78016ab07b1e005aac000026699c4
noncomputable def c567tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732251241136) c567tlll c567tllr
noncomputable def c567tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b320059351eccd9334d42ab20059350008d9334d4002334cd350aaccd334d47b3334cd350aacd9334d4
noncomputable def c567tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35625400000032810000998ca054f602c99e453d899a67918f626699e401540b267918f602c99e4
noncomputable def c567tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22857292260) c567tlrl c567tlrr
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116505777364) c567tll c567tlr
noncomputable def c567trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa64cd4398f602d5cbd000a000143805502d5cbd015499d72f54f62675cbd63d899d72f54f602d5cbd
noncomputable def c567trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a9f64cd898aa7cd336267b1f34cd898aa79933626000b64cd438aa780066267b1e0019899ec79933626
noncomputable def c567trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752039182) c567trll c567trlr
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x63d80002d6d8f602c97cf53d80002d6c05502c97cf53d899a5f3d8f626697cf53d80b25f3d8f600c97cf01540325f3d4f600c97cf53d80002c6caa780166267b1e0059898055000030363d80002c6c05526697cf
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115230709286) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40327317) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16b26734ccc9982c94cd203240030000), (unpackWindows 7 3 5 0xf63caa7b1ec53d802a80028000), c567t⟩
theorem c567tlll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlll.values = true := by
  decide +kernel
theorem c567tllr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tllr.values = true := by
  decide +kernel
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732251241136) c567tlll c567tllr (by decide +kernel) c567tlll_closed c567tllr_closed
theorem c567tlrl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlrl.values = true := by
  decide +kernel
theorem c567tlrr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlrr.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22857292260) c567tlrl c567tlrr (by decide +kernel) c567tlrl_closed c567tlrr_closed
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116505777364) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trll.values = true := by
  decide +kernel
theorem c567trlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trlr.values = true := by
  decide +kernel
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752039182) c567trll c567trlr (by decide +kernel) c567trll_closed c567trlr_closed
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115230709286) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40327317) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 11916893577
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000f00303c40fd00c0c3030f0c0e
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 24716893577
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3c03c4f3000c0c300cc0c3c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff3033c380cec00c0c3
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 10638341217
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0c30f0c00f1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303fc0ef00800e3038003
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 11918341217
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c3100c0c30f0c00f1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c003f3f7c02303b003
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 23438341217
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f3103c7cf13cc3f3000c0c30f0c3c31
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f00bf020308cfd3cf7f3d03f7cfd
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333bccec00ff0e303bc0e3c380ce
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc30c03fc0ffc3f
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 399461337
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f4ff31003c4fc313ff30f0313ccc4fccc0fc30f0cc0303000300c0c03c300cc30f3cc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf033300cc3030f03bfff20c038c003ff3cbff32fc3cbfc32003f7f032fcccbf3f2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 399461357
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf13333ccc00c0c30f0c3c31
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc32303bc0e03f4cfd0cf4f3dfcf7cfd
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 399461377
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3ccc3f3303c333f030000c030303c0c03330
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3c0f7f03d0ccf7f0f1fc0c400f13c3c4303d
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0320f3f4fcfdff3f7f0fd003f430fd3c3f40cfd
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30efc038330e3cc38c003
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 399461557
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4cfc00c0c30f0c3cfc
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc323038ffd33f7cfd0ff7ffd
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 10639941217
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f10cc0f3000c0c30f0c3f30
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c833203f4cfdf0f4f3dfcf7cfd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030fcceff3b0030c38f0effc8c0ef03bf0e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33f3cfcc3c0cf0f0f3c3c03f0cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11919941217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cbf332ffccbf0320f0f400fdff0c800f13ccc4ff313c0c400300c0c03c303f0c4303d
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0303c330f3c33cc3033000ccc030f03bf3f2fffc8300e0000ccf03
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 23439941217
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c3dfcc40f1f3c4f30fcc3c3000c0c300cc3c31
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf233f7cfd3cf7f3d03f7c32
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cfceff3b003fc3bcce303bc0e3c383ce
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcf0f03fccfccff
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 9356917397
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303cc0e000f00303c403d00c0c3000300fd
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 9356917597
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c403d03f4f3000c0c300cc003c
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303cf03c00cc03cc0c0c3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 11916917217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003003c0fd00c0c3003c4c0e
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18316917377
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc0e000f00303c40fd00c0c30303000e
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 23437877217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380fd0308f3000c0c300cc00f1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c3033b003cc0c03f
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 23438357217
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c380c230380f100c0c303cc00fd
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c3c00c303cc0c03f
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 23439957217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e03f40f23038f3000c0c300cc00f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfc3c3c00f303c30f3c3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 24716917217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3cc0f0c3cf0cf0e03f4c0e3cc003030c033003c7003
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2957253217
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab200002e8400000032810001378ca0400001137950158042f300c53000028100000000600000226f180000a00226c21730000281
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158044e0fc05a810b6660158000100cb56000882f642e0000c08002800060e2b200021734a628000302b98a0000c08002a26f60e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706190001) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 11 3 5 0xc85c05ad5902d5802b217318a6b98a53140028000), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706190001) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 2957413217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2000217340000113795ab200002e84002a179ab10158042f300000000328100000000600000226f180000a00226c00004de3281
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56011383f016a042d99805600004032d5800220bc002800060eb98c0000c0a1730000302642e0000c08002a26f60e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 851208831746) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 10 3 5 0x190b80b5ab205ab005642e6b98c63180028000), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 851208831746) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 2957573217
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f76226fdc02dd8042f702f76010bdc02dd889bf7000028008ab00000000060000022af18064320022660056010bdc0
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f37eeec4b7ba17bbb1bdee85eeec4002a17bbb10001578ca040000115795bb20000328405ba17bbb1
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7b810b66e000a0001838002a2af60e016e042d9baec801137e5bdef37eeec6ec800085cd2b20002175590c8000302
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15804560fef76000882fbdd8044e0fc05600004032dee89bd9baf7ba26f66e864c000100cb76000882f
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968280686) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789147794353) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x454089a2af44de042c0040000), (unpackWindows 10 3 5 0x190cdef72dee02deec85eec2dd802b00028000), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968280686) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789147794353) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 2958053217
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e67eeec4b7b99fbbb1bb2000032840000115795bb200002664002a17bbb10000000ca04b7600cfdc0bdd8033f7000028008ab00000000060000022af1800158042f70000055e3281
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdd8001a0fc056011583f0158000100cb7b80cf66ebdee033d9b8b76000882f000a8abd83990c8000302000a000183aec800067e5bb200019f34ac800085d564260000c0805b810b66e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262994430897) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x45515780cf021600200030000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262994430897) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 2958373217
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a17dcb12b2400217759280000a9984200002a665080000a99cb24000368400000032810001778ca040028008bb00000000060000022ef1800158042fb200000117795
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64a0001a15f2c9000686f0158045e4fe10800068579420001a15c05c810b6760158000100c002800060e942a0000c0992d8000302000a8bbd838b96000892f
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270561305346) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11745de042c0040000), (unpackWindows 9 3 5 0xb9cb24c94250842102e5802b00028000), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270561305346) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 2958853217
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab200002e8400000032810001378ca0400001137950158042f300e53800028100000000600000226f180000a00226c21738000281
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158044e0fc05a810b6660158000100cb56000882f642e0000e08002800060e2b200021734a728000382b9ca0000e08002a26f60e
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706190001) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 11 3 5 0xc85c05ad5902d5802b21739ca7b9ca53940028000), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706190001) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 2959013217
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2000217340000113795ab200002e84002a179ab10158042f300000000328100000000600000226f180000a00226c00004de3281
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56011383f016a042d99805600004032d5800220bc002800060eb9ce0000e0a1738000382642e0000e08002a26f60e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993076970370) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 10 3 5 0x190b80b5ab205ab005642e7b9ce739c0028000), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993076970370) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 2959653217
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ec80000281bdd803bf700b760013dc0bdd8004f700056010bdc00000000060000022af180000a0022ac0b7600efdc0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b9dfbbb1000a85eeec405b9dfbbb12dee77eeec6ec8000099d0001578ca06ec8000779500000455e56ec80000ca1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b810b66e64320000e08002800060e000a8abd83aec800077e52dee09eeec6f7b827bbb12b2000217559028000382
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd8000213ef76000783f015804560fc0560000403bdee03bd9b8b7b801366ebdee004d9b8b76000882f
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789067003502) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564448177) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22a004d15780ef021600200038000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789067003502) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564448177) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2959813217
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa85f72c4ac900085dd0001778ca040000117795cb24000368650a0000281a4280000a040028008bb00000000060000022ef1800158042fb200000003281
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5800224bc056011793f0158000100d9280000a1f8520000287e90a0007816cb24001e1b8002a2ef60e64b60000e08002800060e9428001e05805c810b676
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2285593691010) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11745de042c0040000), (unpackWindows 10 3 5 0x5cd2149429964a14832502e5802b00028000), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2285593691010) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2959973217
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19f602bdfc9000a85f72c4b9602bdfc964a00002a740005de32810000045de572c90000da1fb240000a07ec90015ec00158042fb200028008bb00000000060000022ef180cb240057b000000003281
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ec9000786f67d8000255f2c9000786f2e5800224bf2c90007817fb24001e05c056011793ffb3e00559d805c810b676cb3e00559d8002800060e648a0000e0992d8000382000a8bbd8380560000403
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741150328285) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8b801545de042c0040000), (unpackWindows 10 3 5 0x3ecfe59f0173f64b2c933ec2e5802b00028000), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741150328285) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 4236933217
noncomputable def c598tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b7ade818862deb7a09a18b7ade80a89adeb7a0000a0019e80002adeb7a00000000060000019eb1800000b7ac600a862deb7a0
noncomputable def c598tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a180041e82689c1eb7a02a180041e8188600107a09a1907ade80a89c1eb7a0000b07ade80a8641eb7a0621907ade81889c1eb7a0
noncomputable def c598tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298141600) c598tlll c598tllr
noncomputable def c598tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150083e6c40543d6f9b14310f5be6c51343d6f9b10000f58ca0400000cf59562260041e8268980107a00000000ca040003d6f595
noncomputable def c598tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x299eb40e4310083d735134020f5cd000a00010391343d6f5cd44d0083e6c40543d6f5cd4310f5bd734054020f5cd
noncomputable def c598tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152127138225) c598tlrl c598tlrr
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724104710048) c598tll c598tlr
noncomputable def c598trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a2667ad0fa68619eb43e2a2667ad0f988999eb43e9a1800190f8a8619eb43e000b07ad038a86000643e621800190f988619eb43e
noncomputable def c598trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa89c1eb43e2a1907ad0f988641eb43e9a1907ad0f9889adeb43e6218b7ad0fa6862deb43e2a26b7ad0fa689adeb43e
noncomputable def c598trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723213268030) c598trll c598trlr
noncomputable def c598trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150033d8be689801043e01500000c0d0c4000081b9a1800410f8a89801043e9a2707ad0f8a86001043e621800410f9889801043e
noncomputable def c598trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113400008434310083d8bd134020f62f4310000210d1343d6f62f44d0033d8bc0543d6f62f4310f5bd8bc054020f62f
noncomputable def c598trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152125826607) c598trrl c598trrr
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686246437950) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719238158) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x10041ef5bc067c1eb5bd667ac0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c598t⟩
theorem c598tlll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlll.values = true := by
  decide +kernel
theorem c598tllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllr.values = true := by
  decide +kernel
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298141600) c598tlll c598tllr (by decide +kernel) c598tlll_closed c598tllr_closed
theorem c598tlrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrl.values = true := by
  decide +kernel
theorem c598tlrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrr.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152127138225) c598tlrl c598tlrr (by decide +kernel) c598tlrl_closed c598tlrr_closed
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724104710048) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trll.values = true := by
  decide +kernel
theorem c598trlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlr.values = true := by
  decide +kernel
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723213268030) c598trll c598trlr (by decide +kernel) c598trll_closed c598trlr_closed
theorem c598trrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrl.values = true := by
  decide +kernel
theorem c598trrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrr.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152125826607) c598trrl c598trrr (by decide +kernel) c598trrl_closed c598trrr_closed
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686246437950) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719238158) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 5516933217
noncomputable def c599tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba2f28b6281cabca2d8a072aed8b6280002ca2d8a02a2f28b6280002b62d8a02a2ed8b6280000362d180000000006000001a2d180000a001a282e8bb62d8a0
noncomputable def c599tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c004aaa00000003281729d28b6aa0a870012aa8ba1c004aaa1ca7362daa82a1d28b6aa0a87362daa8ba2e004a281cab80128a0ba1cd8b6aa2e874a2daa8
noncomputable def c599tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724641589408) c599tlll c599tllr
noncomputable def c599tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43940956ee54e50255bb901500956ee51740255bb955d00956ee557445b5bb9439516d6ee405445b5bb900000345a5400045b169545d116d6ee54e545b5bb9
noncomputable def c599tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000a68b503957402516dd43940945b754e502516dd539516c5b7405402516dd45d116c5b7557445b16dd439516c5b7517402516dd
noncomputable def c599tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621656797) c599tlrl c599tlrr
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c599tll c599tlr
noncomputable def c599trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2e004915ae8b80124562a2f28b515ae8bca2d45672af28b5158a8bb62d456ba2ed8b515ae8b9a2d456000b28b5038a8b9a2d45672ae68b5159cabb62d456
noncomputable def c599trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d116c5cdd0e545b173753940345cdc05445b173745d116c5cdd17400d173755d00345cdd4e5000091b01500000c0d0e5000091b01500345cdd0e500d1737
noncomputable def c599trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970182104150) c599trll c599trlr
noncomputable def c599trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c68b551ca87362d547729c001951ca871a2d547ba1c68b551d4e502517372a1c001951d574025173701500945cdd174025173743940945cdee870006547
noncomputable def c599trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10e5000094b5394000252dca7001254745d0000252d574000094b729d28b551ca870012547729cd8b551ca874a2d547ba1d28b551ee870012547
noncomputable def c599trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197391525191) c599trrl c599trrr
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435934332727) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727897102) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a316c4068ca2d6c5a68b40030000), (unpackWindows 13 3 5 0x3957ba2e545dca75d0e2a1ca7290e52ae845d002a00028000), c599t⟩
theorem c599tlll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlll.values = true := by
  decide +kernel
theorem c599tllr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tllr.values = true := by
  decide +kernel
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724641589408) c599tlll c599tllr (by decide +kernel) c599tlll_closed c599tllr_closed
theorem c599tlrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrl.values = true := by
  decide +kernel
theorem c599tlrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrr.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621656797) c599tlrl c599tlrr (by decide +kernel) c599tlrl_closed c599tlrr_closed
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trll.values = true := by
  decide +kernel
theorem c599trlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trlr.values = true := by
  decide +kernel
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970182104150) c599trll c599trlr (by decide +kernel) c599trll_closed c599trlr_closed
theorem c599trrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrl.values = true := by
  decide +kernel
theorem c599trrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrr.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197391525191) c599trrl c599trrr (by decide +kernel) c599trrl_closed c599trrr_closed
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435934332727) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727897102) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 8076933217
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0fc40fd30383f000c0c303cc00f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 9358213217
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0bcc20fc40fdf008c313cc4f3000c0c300fc00f1
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0ccce3038f0e3f3b0c3
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 9358373217
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0bcc203f43f100f7c023cc43f030c4f3000c0c3003c00f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfcc3f00f303cf0fc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 9359813217
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f103f4c3100c0c300fc0f31
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cfceffc8c0e333b003
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 9359973217
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf203f43f10cf7c323cc43f030c4f3000c0c3003c00f1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 10637253217
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc003f0000c03030cc0c033f0
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff400fd303f40ff1003c4c0f130fc4cff1
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecfc08300ecc03b33020c00b30020cc083f02
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc0cf30f3cc003ccf383fcecff38c00f
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
