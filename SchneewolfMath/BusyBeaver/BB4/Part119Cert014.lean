import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1075M : Machine 4 := unpackMachine4 747897557
noncomputable def c1075tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c1075tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f0fff0fffc0f3f0fc3c0fcf0ff3c3f3f0
noncomputable def c1075tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c1075tlll c1075tllr
noncomputable def c1075tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfcffcf0f0fcfc3f3f33c3f0f3fc3c3ccf0ff3c
noncomputable def c1075tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30340c0100307fffc3cff3f3fc3fff00001
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c1075tlrl c1075tlrr
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1075tll c1075tlr
noncomputable def c1075trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd0f334fccd0cf3430cd0cc340f0d0fc34f0cd
noncomputable def c1075trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc803320ccc80c323ff3400320c0c83c32
noncomputable def c1075trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1075trll c1075trlr
noncomputable def c1075trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f333f0cc33333ccccf033000f80c3e0c0cc3c33
noncomputable def c1075trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf3f30ffccfcf30c3ccf0f30f3cc33f3
noncomputable def c1075trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1075trrl c1075trrr
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1075t⟩
theorem c1075tlll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlll.values = true := by
  decide +kernel
theorem c1075tllr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tllr.values = true := by
  decide +kernel
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c1075tlll c1075tllr (by decide +kernel) c1075tlll_closed c1075tllr_closed
theorem c1075tlrl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlrl.values = true := by
  decide +kernel
theorem c1075tlrr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlrr.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c1075tlrl c1075tlrr (by decide +kernel) c1075tlrl_closed c1075tlrr_closed
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trll.values = true := by
  decide +kernel
theorem c1075trlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trlr.values = true := by
  decide +kernel
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1075trll c1075trlr (by decide +kernel) c1075trll_closed c1075trlr_closed
theorem c1075trrl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trrl.values = true := by
  decide +kernel
theorem c1075trrr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trrr.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1075trrl c1075trrr (by decide +kernel) c1075trrl_closed c1075trrr_closed
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 747897577
noncomputable def c1076tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x967caabdf259ecc2f7c979b307da259ce4af7c967a2abdf25e4e49f68979a2a7da1d5c00d9400000000c00724000300967003d5925e72a9f68
noncomputable def c1076tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8dd0d9b1740319b3075000a2a81440032aa05131d0d9b17401103922dde340e48b632c340e1d000392304442c340e1d2c70034094002cc1431
noncomputable def c1076tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50177) c1076tlll c1076tllr
noncomputable def c1076tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x207f2aa5778dfcaa950206a8aa5778daa2a950147f2aa565df2a9a8d977b306a365dce49a8d000a2a82040032aa081977a2a6a34051aa2a95
noncomputable def c1076tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8e549fcb95496a7f2e58e5c1aa37549527f2e582549fcb96396a6a8dd525c1aa375496a6a8dd82549aa37639526a8dd825a9aa37609706a8dd
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88401684701) c1076tlrl c1076tlrr
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238598959221) c1076tll c1076tlr
noncomputable def c1076trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5254afde7a0952bf79ede30002c38031039d4ade340e752842c0007028cb0001c0a09707f2e58e5a9fcb9549707f2e58e5c1fcb94010000b0e
noncomputable def c1076trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xde36a896a8081fca5aa8250f5de7a3943d779e0206a896aa0970bf79e8e5c2fde7a396abf79e525aafde7a096abf79e525c2fde794943d779e
noncomputable def c1076trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152826541982) c1076trll c1076trlr
noncomputable def c1076trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x82549ae68e39526b9a32c7000240cc7434173b8dd0d05cec0519b25c2de366c970a5df2aa3be9773928efa5de8aa3be977b308efa5dc00e3d6
noncomputable def c1076trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x209707e7cb8e5c1f9f2e39527e7cb825a9f9f2e396a7e7cb5250d99ece3943667b38e5a9ae68e09706b9a38e5c1ae68e09527e7cb
noncomputable def c1076trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139966462371) c1076trrl c1076trrr
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238605346218) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139966542565) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0x7f2b3066ccaaa2a6a8c1fa9f49fc1aa9a49a0d93920d040e003000), (unpackWindows 15 2 6 0x9778e5825525de30208dd31d01400c8cb10b2c7004000), c1076t⟩
theorem c1076tlll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlll.values = true := by
  decide +kernel
theorem c1076tllr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tllr.values = true := by
  decide +kernel
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50177) c1076tlll c1076tllr (by decide +kernel) c1076tlll_closed c1076tllr_closed
theorem c1076tlrl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlrl.values = true := by
  decide +kernel
theorem c1076tlrr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlrr.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88401684701) c1076tlrl c1076tlrr (by decide +kernel) c1076tlrl_closed c1076tlrr_closed
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238598959221) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trll.values = true := by
  decide +kernel
theorem c1076trlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trlr.values = true := by
  decide +kernel
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152826541982) c1076trll c1076trlr (by decide +kernel) c1076trll_closed c1076trlr_closed
theorem c1076trrl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trrl.values = true := by
  decide +kernel
theorem c1076trrr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trrr.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139966462371) c1076trrl c1076trrr (by decide +kernel) c1076trrl_closed c1076trrr_closed
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238605346218) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139966542565) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 2027905217
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcc13337ccd03070c100c3030f0c0cc1
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3ef0cc33ef3c803ec0fb33e
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 3307905217
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccd00c80c100c3c30c0070c1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffcf8c33f0cf33ef3c803e0cf8f3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 4587905217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f33703230cb0c100c3c300304ccd
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0ccf3e00f833eccfbf3e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 9707905217
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c8c0d00c3c300307c0d
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3ef0cfc3ef3c803e30f833e
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 10987905217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c32f0c8ccd00c3c300307ccd
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff3ef0cc33e00f8c3ef0f8f3e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 14827905217
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf803e0cfbf3e33cbccd30c80c100c3c303337cf2
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 16107905217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0070c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcf8c33f0cf33ef3c803e0cf8f3e
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 17387905217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcfbc330cfbcf200f8f3ef0cbccd30c80c100c3c303334cf2
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 18667905217
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf803e0cfbf3e33cbccd30c80c100c3c303337cf2
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 22507905217
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf803e0cfbf3e33cbccd30c80c100c3c303337cf2
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 23787905217
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233c8ccd00c3c300307ccd
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef0cff3ef0f833e3cf8cfe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 2027913217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc133343c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc330c3f30f30f80fe30cbc3200fb0fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 3307913217
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f00fbc33cc3cccdf3340c100c3c30c304c32
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4587913217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f33703230cb0c100c3c300304ccd
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0f00f8c33f0cc30f
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9707913217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3defa250013483df40000000320122ce000e894004bdef7d0000000006016748000180001a3a41f20004c1ef7d0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45807481f0000f7d120c00041f448300014849a4c002000058e00083a424b4000520fa3501160000e088b38000483
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69138981) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d0748520f83def7bc0018000), (unpackWindows 4 3 5 0x116459c0020000), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69138981) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 16107913217
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3300fb03e0cffccdf304ccdc304030f0c00c13304c32
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 17387913217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cfcf200fbc3ff0cbccd30c80c100c3c303334cf2
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 22507913217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343ff0003043cf0000c3f0300c3c033f0
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc033303ccc003e00f340fcd0c0c8f033
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 23787913217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333e3ccf8003e3c3cbf0f2fc0fbf0cd0c0c800c1000c3f0303c337f032
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0cff03f0ccfcfcfeff3f80cfe3c3fbf0fe0f3f8f033
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 747929537
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03f803e30cbc3230f8cfe
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 747969237
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3200f8cfd03070c1f3f4fcc0f333cc0330030f0c000cc333fcc
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 747969257
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03f40c10f070fd3f33ff00f303f000c3c303fc3fcc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0f803e30f8c323ff7ffdf0c80fe
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 747969277
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307fcc03073cc00c3c300f30fcc
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3f803ef3f4c32f0c8c3e
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 747969337
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff000033f0f0ff3c3f3f0ff0c3f330000c3f030030c3ff30
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cfc333f30c03c30ff0c3f033fc0c3c033f00c0f030f30c
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c8fcfd3cff4fffdfff3000c10cf33f3cc0ff30f0fd
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8003e030f8f333
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 747969437
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc33f3f40c133f4c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 747969457
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0cccfdf3f4c323ff3ffc00c3c300ff00c1
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 747969477
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe00f8c32f0cbc3e33f7ffc03043fc00c3c303ff3cfd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 747969537
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c80c10f04cfd0ff0ffc00c3c300fc3ffc
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 747969557
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0f04cfdf3f4ffcfff03f000c3c300ff00c1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03f803e30cbc3230f8cfe
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 747969577
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032000f8f0fdfc3f430323cff3f3fc000c3f0300cff000c1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 747977217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 747985217
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fef0cbcfd30c80c100c3c3033f403e
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 4587993217
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0c100c3c300304cfd
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc3330f80fec3f83cf
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 10987993217
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03e000f8f03e3cfcbf0f20cfcbf3f2fc0cbf0fd0c0c800c1000c3f0303c3f4f0f2
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff00f3c33c33cf3c0ccff3effcf80f3e3ccfbf33e0fcfbf033
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 16107993217
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc03ef0cc3ff33f7cfd00c3c300304c32
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 17387993217
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3fbc3e33fbc33f0cbcfd30c80c100c3c3033f403e
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 18667993217
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff00fbcfd30c80c100c3c3033f7c33
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 23787993217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc320fc803e33f7cfd00c3c300304c32
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffef3f83fe3ffbc33
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 1067873257
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13333ccc00c00f0c3c00c1
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe00cc03ec034c32f0c8c3e
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 1067913257
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c10f04ccc00c00f00333ccc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccc3e30cbc3200f80fe
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 1067969257
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f703d03f40c13f33fcc0f07cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3f80fe33f83fe30fbc3200fbffdcff4ffd30cbc3e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1067993257
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320ff73fd03f43c1c0f70fdff303cc3f30ccc00c03f0f3300c1
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cfffef0cfcf30ff8cfef3fbc3e00f8c3e03f8ffe
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 6187841297
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13333ccc00c00f0c3c00c1
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8033f0ccc3e30cbc3200f80fe
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 12587841297
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c10f04ccc00c00f00333ccc
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc33003c03300f8c3e03f8c33
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 25387841297
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3ef0c83c130c803eff303cc3f30ccc00c03f0f3300c1
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff3ffcc0fff3cfc3333ccffef3f83fefff83f3
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 1067841337
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c833cc0ff3000c103c3030cc000c00c3000c303ccc
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8003e030f8f333
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 1067849357
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c13333ccc00c00f0c3c00c1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e03fb0fe30cbc32cc34f0dfc3403e
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 1067857357
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c803e0304030333030d
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1067889357
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c800c100c340f0d0f33033cc000c00c300c3303fcc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8003e030f8f333
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1067929357
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff4c3200f80c100c0cf0333033d
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 1067937357
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ef0cf33d30c803ec304cc100c0ccc030433d
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 12587841377
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf2f3300c100c00f033303c1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc33003cc0ffcf80fe30f833e3cf8033
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 25387841377
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0fbff2f3c8ff200fbc320f04c32f3300300fc0ccc0304cf2
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcfffff83fe3ff8cfefcf80fef3fbc33
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 2347841397
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c13333ccc00c00f0c3c00c1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f03fb0fef0c803e30fbc33
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 3627841397
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00fbc3303040303330c32
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 4907841397
noncomputable def c1132tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b265d934cb7400264734dd000991c0009d9768b0045800991c0000000060000076911800001d975e42cdd000991c
noncomputable def c1132tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb375d9764d08bb765d93422f3d9764d34dd265d93422f299764d2cdd265d934cb7499764d004b765d934
noncomputable def c1132tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599993473332) c1132tlll c1132tllr
noncomputable def c1132tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058eb3740000e0b2dd0000382d3740000e080004baf201d375d9764d000000032010001488c8040458000382
noncomputable def c1132tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd3740025b2acdd00096cacb740025b2804b00096ca000899756f8002765d5be01172ed33188bc80096ca
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 661198222) c1132tlrl c1132tlrr
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495422187828) c1132tll c1132tlr
noncomputable def c1132trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34dd765d6ca22f3d975b2acdd765d6cacb75d975b2b4dd265d6ca22f29975b2acdd265d6cacb749975b288bb765d6ca
noncomputable def c1132trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e5a000349c0004bb4893259a000349c8b3800048322f3d975b480458132cf601172ecb3d9ba38000483
noncomputable def c1132trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600396125906) c1132trll c1132trlr
noncomputable def c1132trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x966cbb2eeb5d9a04cbbad7968132eeb6e9a04cbbac045cbb2b67000804cacbc0024bb2edb01172ecbb6c9668132eeb
noncomputable def c1132trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6e9b2ecb5dd766cbb2d775e5b2ecb5dd7968132d775e5b2ecbbadba6cbb2eeb5d9a04cb5ddba68132d77
noncomputable def c1132trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608141975275) c1132trrl c1132trrr
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900120378663) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599993472714) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xecba99765da4bb20265da440048000), (unpackWindows 13 3 5 0x69bacb7566e88bc9176012cdd35796aecd259a022c0020000), c1132t⟩
theorem c1132tlll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlll.values = true := by
  decide +kernel
theorem c1132tllr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tllr.values = true := by
  decide +kernel
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599993473332) c1132tlll c1132tllr (by decide +kernel) c1132tlll_closed c1132tllr_closed
theorem c1132tlrl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlrl.values = true := by
  decide +kernel
theorem c1132tlrr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlrr.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 661198222) c1132tlrl c1132tlrr (by decide +kernel) c1132tlrl_closed c1132tlrr_closed
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495422187828) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trll.values = true := by
  decide +kernel
theorem c1132trlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trlr.values = true := by
  decide +kernel
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600396125906) c1132trll c1132trlr (by decide +kernel) c1132trll_closed c1132trlr_closed
theorem c1132trrl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trrl.values = true := by
  decide +kernel
theorem c1132trrr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trrr.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608141975275) c1132trrl c1132trrr (by decide +kernel) c1132trrl_closed c1132trrr_closed
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900120378663) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599993472714) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 8747841397
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200f8c323cc8cf23330fcc00c0c0c3c300c1
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccfffcc00ff0cff33f3cfc0f
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 11307841397
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbfcc03043c13333ccc00c00f00330fcc
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe3cfbf3e03f83fe
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccfffcfc0f3ccff33f3cc30f
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 12587841397
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80c10f04c32f330fcc00c00f03333fcc
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f8ff2fcc8cf2f3cbff2
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfffe00cfc33f3f83fefcf80fe33f8ffe
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0fffcc00f303c30f
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 16427841397
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc03ec0fbc33c304cc100c0ccc0304c32
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 17707841397
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03ef0cc33f33c8c32f0cbccc00c0ccc0307cf2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 18987841397
noncomputable def c1138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc03043c1f3303cc00c00f03330fcc
noncomputable def c1138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c1138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1138tll c1138tlr
noncomputable def c1138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfffef0cc333f3f83fefcf80fe33f8ffe
noncomputable def c1138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3ff3ccff3ffcc33f
noncomputable def c1138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1138trl c1138trr
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tll_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tll.values = true := by
  decide +kernel
theorem c1138tlr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tlr.values = true := by
  decide +kernel
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1138tll c1138tlr (by decide +kernel) c1138tll_closed c1138tlr_closed
theorem c1138trl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trl.values = true := by
  decide +kernel
theorem c1138trr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trr.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1138trl c1138trr (by decide +kernel) c1138trl_closed c1138trr_closed
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 21547841397
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc03043c13333ccc00c00f00330fcc
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbcf23ccbf3233c8ff2
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3ffccfcf3ffcc33f
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 24107841397
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320304c32f0c8fcc00c0cccf333fcc
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8ff203c8cf2f3cbff2
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333ffbffef0cccfe3cfbf3e03fbcfe
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 25387841397
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc80c10f04c32f330fcc00c03f03333fcc
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3effc803e33cbcf23fc8c3e
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3303cfcf33ffbffe33fbcfe0ffbc33
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1067897437
noncomputable def c1142tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1142tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf0f33c0f0f0fc3cff0f0303c3c0f0fff03cfc3f3f0fffc3f03c
noncomputable def c1142tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1142tlll c1142tllr
noncomputable def c1142tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f003fc033f03cfc3f3f030fc3c3f3ff3c0fcf0ff3c003f3f0fc
noncomputable def c1142tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc034f00d0300400c100034fffcffff00ffc3cff3f3fc0fff00001
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1142tlrl c1142tlrr
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1142tll c1142tlr
noncomputable def c1142trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc37ff0dfcc340f0d0fc34030d0cc34fc0d030343c0dff034f30d
noncomputable def c1142trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff340032fcf343fcd3ff37fccd0cf343ccd3c337f0cd3f334f3cd
noncomputable def c1142trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1142trll c1142trlr
noncomputable def c1142trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ccfc33030f830333c0cc0f320fcc80332030c83c320ccc8003e
noncomputable def c1142trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff33ffccfcf30cfccf3f30c3ccf0f33cccc3f333fccc3cf3
noncomputable def c1142trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c1142trrl c1142trrr
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1142t⟩
theorem c1142tlll_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlll.values = true := by
  decide +kernel
theorem c1142tllr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tllr.values = true := by
  decide +kernel
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1142tlll c1142tllr (by decide +kernel) c1142tlll_closed c1142tllr_closed
theorem c1142tlrl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlrl.values = true := by
  decide +kernel
theorem c1142tlrr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlrr.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1142tlrl c1142tlrr (by decide +kernel) c1142tlrl_closed c1142tlrr_closed
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trll_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trll.values = true := by
  decide +kernel
theorem c1142trlr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trlr.values = true := by
  decide +kernel
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1142trll c1142trlr (by decide +kernel) c1142trll_closed c1142trlr_closed
theorem c1142trrl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trrl.values = true := by
  decide +kernel
theorem c1142trrr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trrr.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c1142trrl c1142trrr (by decide +kernel) c1142trrl_closed c1142trrr_closed
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 1067969437
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc33f3f40c133f4c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1067977437
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7cfc0307c3c00c3c3033f03c1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1067985437
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfe00fbc3e33f83fe
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1067977457
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03043c100c0cfcf3f3c3d
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 12587841497
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03330f80fef0cfc320f04c32f3f003003c0cfc030403e
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 25387841497
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c803e30f80c10f04cfc00c03f0f3f0c32
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffef3f83fefffbc3f
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1067841537
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1067849557
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c133f3cfc00c00fcc3f00c1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e03fb0fe30cbc32cf34fcdff3403e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1067857557
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x340cd3f043c1cf07fc10307cfc00070fc00c00fc33f30c1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0fe00f8c3ec3f803230c8fcd0f373cdff37c32
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1067865557
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0fec3f803e30cbc3230f8fcd0f373cd030403033f3cfcc307fcd
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1067929557
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c803e030403033f03fd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1067937557
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd3f043c1cf07fc10307cfcf0070fc00c00fc33f30c1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0fe00f8c3ec3fb03230c8ffd0ff73fdfff7c32
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1067945557
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0fbc3200f8cfefff43fd3ff7cfc00c0cfc0304c32
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1067969557
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1067977557
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c3203043c100c0cfcf3f03fd
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1067841577
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffe00f8c32f0cbcfc00c0cfc0307c3e
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 2347841597
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e30cbc320304ffcfff03c10ff0cfcf3f00fc00c03f0c3f33fc
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcfffcc3f33fcc3cffff83fe3ff8cfef0f80fef3fbc33
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 4907841597
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fc3303fb0fe0f3c03e30cbc32030403033f3cfcc304c3e
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 6187841597
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fc10f073c1ff07cfc03070f000c00f033f30c1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fc33003f0fe30f80fe00cc0cf
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 8747841597
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80c130c8f323cf0cfc00c033030f0ffc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccff3cfff30cfbc33fccfc0f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 11307841597
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c10f07cfc00c03f033f03fc
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8ff20cc8cf2f3cbff2
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe3cfbf3e03fbcfe
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fc0f33cc3f33fcfccf
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 12587841597
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc80c10f04c32f3f0ffc00c00f033f3ffc
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3effc803e33cbcf23fc8c3e
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc330ccff333ffbffe33fbcfe0ff8033
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 15147841597
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff00fbc33030403033f0c32
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 17707841597
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0cccfef3f83ff00f8c32f0cbcfc00c0cfc0307c3e
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 18987841597
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3200fbcfc00c0cfc0307c33
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 21547841597
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e03043c130c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0cc3f30ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 24107841597
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f200f80c100c0cfcf3f0c32
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffef3f83fe3ffbc33
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 25387841597
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8c32f0c803ef3f00c100c03f033f03c1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ffbffe33fbcfe0ffbc33
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1131849537
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0f04ccdcff30fc0ff00c1c0f0ff0ffc3cf000c0cf00fc00fc
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0f803e30f8c323f37fcdf0c80fe
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1131849597
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32ff34c320f34ccdf334fcd03043fccff00fc00c303cc3f03c1
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff3f3cfc3333cc3f33ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 21611873217
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32ff34c320f34ccdf334fcd0304ff0ffc3cf000c0cf00fc03c1
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ffc33c0ff0ff3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1131889237
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07f0c03070c10c3330c00c00f0c3c0f0c
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e03fb0fe30cbc32ff04ccdf33403e
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1131889257
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c803e03040300c30ccd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1131889297
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c13c33f0c00c030ccc300c1
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fef0cc0f300f8c3ef334c32f0c80fe
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1131889337
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c83ccd0cf343fcd03c3000c1000c00c3000c3030cd
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8003e030f8f333
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1131889397
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc833cd0ff3430320030430cd000c0030c03c303ccd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf3030ccfc33000f80c3e3c0ccf333
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1131889457
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ef0ccccd30c803e03070c100c033cccf0cc1
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 2411905217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f304ccdf3370c100c30300304cc1
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3ef0cc33ef3c803ec0fb33e
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 15211905217
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf803e0cfbf3e33cbccd30c80c100c3c303337cf2
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 2411913217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3373c13f07fc103070c100c00f0c3c03c1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f03fb0fef0c803e30fbc33
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 8811913217
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc83fcd0c0c83c320c3343ccd000c00c300030433cd
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3cfcf33cfccfff33ccccff33030f8f0333f0ccf0f3
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
