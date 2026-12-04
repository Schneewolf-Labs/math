import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c706M : Machine 4 := unpackMachine4 11969832677
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c3c3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0ccc83f320300c3fcd0c0c83ccd0030430cd0cf343c32
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 12033832677
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x304003c030f0f3f03c3c0fcf03ffc03f300ccc0f3300f0c000300c0c0f0303f0c0ff30
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00c0c030f0fcc83c320ccc80c030c0c83fcd000c83ccd0c3340ccd0cf340c32
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 12353832677
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0c3300c3c33320ff3430320fcc830cd000f000c13cfc000303c0c0f0f03ffc033cd
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 12609832677
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c33320fcc80c330ff3430320c3343ccd0cf343c32
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 12673832677
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c334303c030f03c3c3ffc3fff0ff3c0f3f0fcfc0003c
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc320ccc830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f000cc0c330fcc8ff32003c80c0f
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14465832677
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0003c0cfc0f3f00ffc0ff300c3c00c30000c0f0303f0c03cf0
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0f0c83f3203c0c0fcd0ff343ccd0030430cd00f343032
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 14593832677
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc030303c0c30320333403cd030c800c10f3c0003c0fcc000303c0c033300c3c030cd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 15297832677
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc033f033cc303203ccc03f30c334003c0030430f0000c0f0300f3c003cd
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 15361832677
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfccc13334c32c0f00c100c3c3000f30c1
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 16641832677
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cbc3233c833ff3340c1333403c00c3c30f0f0c32
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 17985832677
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcccd30c8cc3c0f00c100c3c3000f30c1
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 18049832677
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc033334c32330c0c1c30403c00c3c30c00700d
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 18305832677
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3cf3f3c0307c3c00c3c3000f033c
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cffcf230cbc3233c8cc3
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 18369832677
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d0000400c1000f0f3f03ffc00c3c3c3c0f3303fcc00c30000c0f0303f0c0fcf0
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0ff0c033f0f30c0c030c30c33c30ccc830320f0c833cd0c3343ccd0ff343f32
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 18625832677
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3233cc33ff3340c1333403c00c3c30f0f0c32
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 18689832677
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c3030f0c3c01
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f33cfcf3f334c32f0ccc3f
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 20488232677
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9268382dae000000032012264382d2d24990e0b4b42268382dae1347000048c0000382da41c938000180000000006008938000180000800012300020e0b4b4
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x801c169d34700705a7a3920000e080448070a2e4c9201c28b8044c16d9514c9305b654489a00037410112000e0768e4800381d9268000dd040448000382
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68604417) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe0382c0018000), (unpackWindows 10 3 5 0x249a1134926444c93472649a39202240020000), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68604417) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 20491432677
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804000496d2010008392d2d089a0e4b8bca468392e2f1347800048c8d1e0001231e938000180000000006008938000180000800012300000e4b690
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x134780725a78d1e01c969c89a00037caa468000df2800200725a7011201ca8b93488072a2ea3d2000e4740448000382a3d20000e0a3488072a2e
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843357) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe4392c0018000), (unpackWindows 10 3 5 0x291a11348d229a46347a68fa3d202240020000), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843357) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 20501032677
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10f04ccdf3f03fcfcf00fc33f3ffc
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcf23fcbff23ccbf32ff34c32f0c8cf2
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cffcce3c3bf0e3338fce
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 20510632677
noncomputable def c725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdfff00c133f3cfc0ff03c1
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c725tll c725tlr
noncomputable def c725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2303bc0e33cbcf2f0c8f32fcc8ff2
noncomputable def c725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f333bcce3f38c3f
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tll.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tlr.values = true := by
  decide +kernel
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725trl.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725trr.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 20517032677
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccdf337ffc33f3cfc0ff00c1
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 20520232677
noncomputable def c727tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03c3f3c3fcf0000f3f030000c3c0303c0c00cf0
noncomputable def c727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fc3fcf3ff3c003f3f33cfc0f3c33c3ccf3cf3c
noncomputable def c727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c727tlll c727tllr
noncomputable def c727tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0013f3f3fcfc3c0043cfcfc3f00cfcf33f33cfc
noncomputable def c727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334f3c1fcf07fcc13c307f0c13f30403c1
noncomputable def c727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c727tlrl c727tlrr
noncomputable def c727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c727tll c727tlr
noncomputable def c727trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fcf343032cc0cb33cd3c337f0cd0cf34f3cd
noncomputable def c727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333e0c0fb303efc0fb33f2fc3cb3cf2ff3cbf3f2
noncomputable def c727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c727trll c727trlr
noncomputable def c727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fffcf8033ff0cff3f3e3ccfbf33e0fcf8ff3e
noncomputable def c727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcff3f3f3fcffcf3f3ccfff33f03cfc3f3f
noncomputable def c727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209727) c727trrl c727trrr
noncomputable def c727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c727trl c727trr
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c727t⟩
theorem c727tlll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlll.values = true := by
  decide +kernel
theorem c727tllr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tllr.values = true := by
  decide +kernel
theorem c727tll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c727tlll c727tllr (by decide +kernel) c727tlll_closed c727tllr_closed
theorem c727tlrl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlrl.values = true := by
  decide +kernel
theorem c727tlrr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlrr.values = true := by
  decide +kernel
theorem c727tlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c727tlrl c727tlrr (by decide +kernel) c727tlrl_closed c727tlrr_closed
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c727tll c727tlr (by decide +kernel) c727tll_closed c727tlr_closed
theorem c727trll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trll.values = true := by
  decide +kernel
theorem c727trlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trlr.values = true := by
  decide +kernel
theorem c727trl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c727trll c727trlr (by decide +kernel) c727trll_closed c727trlr_closed
theorem c727trrl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trrl.values = true := by
  decide +kernel
theorem c727trrr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trrr.values = true := by
  decide +kernel
theorem c727trr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209727) c727trrl c727trrr (by decide +kernel) c727trrl_closed c727trrr_closed
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c727trl c727trr (by decide +kernel) c727trl_closed c727trr_closed
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 20523432677
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccdf337ffc33f3cfc0ff00c1
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 20533032677
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c729tll c729tlr
noncomputable def c729trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32ff34c32f0c8cf2
noncomputable def c729trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c729trl c729trr
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729trl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729trl.values = true := by
  decide +kernel
theorem c729trr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729trr.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c729trl c729trr (by decide +kernel) c729trl_closed c729trr_closed
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 20539432677
noncomputable def c730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c730tll c730tlr
noncomputable def c730trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8ff2ffc8c3e33cbcf2f0c8f32fcc83f2
noncomputable def c730trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tll.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tlr.values = true := by
  decide +kernel
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730trl.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730trr.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 20542632677
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fc00f3c3c0cf3cf00fc3f3000c3c3003c3ff0
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c8ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33f8c3ef0f8f3ef3c8ff23ccbf3233cbff2
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f3ffbffe0cfc0ff
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 21761832677
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64de01c26b1f37800048c001801c26b0002000048c0000000060089380001807a4e0000601937800048c
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb82d8c4044800381d9bd2000e0740000003201001905c26b1937c1709ac7cdf05c26b00000e0b611
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145202407852) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x326382df080c980037c29be6000df0804480003829be6382e0f40c9ae0b83d9be6b82e0f66f48000382
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cdf05c173c00641705cf64df05c173d93780705a70326b82df0a6f9ae0b7c2000801c169df3780705a7
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678329489346) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54104471613) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x20b800705c16382c0018000), (unpackWindows 9 3 5 0x4df30326f9bd937800c9bd202240020000), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145202407852) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678329489346) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54104471613) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 23045032677
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f003ccfc3ff0c0f3f30c3c3c3000c3030ccc3cf0
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff04cc103070c1f307cfccff3f3cccf0f3cc3f3ffc
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf203cb0f2f3cbc323ccbfcdf334fcd30cbf32
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3f3bfceccff0ce333bf0ef038f0e033bcce
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 23051432677
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c1cccf0f33cfccf0303cfc0f3f030000c0f030000f0333c
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cb0cf2c03c8f0f2fc3c8f032fc0cbf0cdcc334f0cd0c0c800f2
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3338ccce30c3bc30e0333bfcf200c3b3cf2f33c83cf23f3cb030e
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ff0cfc333fcccfc033fc0cfcfcce0f33b3cceff338c33f
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 23054632677
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f20c0cbf0323c33400c10c337f0cd3ccf3f03c0ccf3f030000c0f030000f3f33c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ff0cfc033f30cfc333f3f3380cce0f338fcf2033c83cf2ff3cbfcce
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 23061032677
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00c1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fcbf3230cbc323cc80f2
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffccefc380ce333bfce
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 23077032677
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340c1fcf3cfcfff0ccd
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fc80f2f0c8f32fcc8cf2
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 23080232677
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf033cccf0c3c00f303cf0f33f0c3c3cf0ccc0030c0c3c30fcc3ff0
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d3037c0d3f04cc1f307fc10307c01fc073fcc3f3cfcfff30c1
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c738tll c738tlr
noncomputable def c738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbcf2c3c8cf23fcbf32f0c8f32ff34ccdf334fcd30c80f2
noncomputable def c738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ffffbcfe3ffb0fefcf80fe33f803f
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trl.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trr.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 23083432677
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff340c1fcf3cfcfff0ccd
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fcbff230f8cf23ccbf3203cbcf2
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 23086632677
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd0c0c800c10c334f0cd000f3f03c000c0f030fc0c0333c
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0f3f8fcfe3c3c80cf2033fbfcfe
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 23093032677
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3cf3c03f000c3c30fcc3ff0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10f04ccd0ff0ffc03f0cfcf3f3ffc
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f8cf2f3c8ff23ccbf32ff34c32f0c80f2
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3f33fbcfe3cfbf3e03f8ffe
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 23099432677
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37ffc33f3cfc3ff00c1
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f23fcbff203c8cf2f0c8f32fccbcf2
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe03f8cfef3f8ffe
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 24833832677
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0f3c0003c003043f30000c0f0300ccc030f0
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0f030330c033200f343032030c80303
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 25089832677
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0c0343c0d030f0fff0000f000c13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc00f3033cc0c3f0ccc830320f0c833cd0c3343ccd0ff343f32
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 12033872677
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00300c8c32003c0c103f7c3000c0c3000f0cfd
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 12673872677
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3203c800ff3f40c133f403c00c3c3030f0c32
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 24449872677
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff0fc3c330fc0ff0ff40fd33f403c00c3c300304c32
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 24833872677
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0cc320ccbc3f33f403c0304cf000c3c303fc03fd
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 25089872677
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30c8cfd3ff403c00c3c3003043f3
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1294688677
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03f0c133f4c320ff33fc00c3c3000f00c1
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 2574688677
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b00fc304cfd30cb3fc000403c00c3c300ff00c1
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 3854688677
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103f04c3fc00ff303fc0030703f030fc0f030000c0303000fc0003c
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc338c00fc00c830320c33b00fd0c3f73fc133f043fc1003f730fd
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 7694688677
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3003c30fd03f0400fd0c0c8003c00ff0f030000c0303000fc000c1
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 8974688677
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30c8cce33040c1c304cfdcff303c0ff3c3000c303000f0c01
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 10254688677
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33f4c3233383fc00c3c3000f00c1
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 15374688677
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30c8cce33040c1c304cfdcff303c0ff3c3000c303000f0c01
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 16654688677
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0ff0c133f4c320ff33fc00c3c3000f00c1
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 20494688677
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04003c00ff00ffc0cfc00ff0000c0f0300c3c03ff0
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce00ff40ffd0c0c83fce
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 21774688677
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec0fccfdc304cc130c83fccff003c00c3c30c0f00c1
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 23054688677
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3c3c00c3c3000f03fc
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338cf2f3f4c32f0cbcf2
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 10270688677
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c3383cce0c0c830fd033f40c3200304003c00ff03330000c0f03000fc00fc1
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1326688677
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff003c00c3030f0c303c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8cfef3f8cfdc304cc1f307cfd
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 2606688677
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbcfdc304cfd30cb0013ff3ffc0ff0030f0c003ccff00c1
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 3886688677
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a9f3aceaa08d78071aa87a9f1aceaa08d7c6b3aa80008000123000200716a40000000060089380001807a8e0000601ea78071aa8
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53d559d66f54f50e359bd6bd438d66f40468e359bd0112000e2754f5000389d00091acdad00024eb36b40000000c805af5000389d
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 607686179496) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11a38d5f3804680037c653d438d5f39af50e357ce6bd40000e094f500037c6011b59d66f4044800038253d40000e09af500037c6
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x235f3acd55dea7c6b3557235f1acd55dea7ceb3557235e000143dea780715576bd559d5f38046d6757ce7a9e000143c8d78071557
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440246880206) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852563741117) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d471aceb38d6601c40018000), (unpackWindows 8 3 5 0x235ef53c046b5ea53d402240020000), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 607686179496) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440246880206) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852563741117) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 7726688677
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3f8c3233f7cfdf0cbffc0ff0ffc30f0030f0c003cf0f00c1
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 14126688677
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fcc3233f7cfd33f8ffcfff003c00c3c300ff00c1
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 15406688677
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0073fc3ff3ffc00f303c00c3030f0c03fc
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c8cfef3f8cfdc304cc1f307cfd
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 16686688677
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0cbcfd30c8cfe0304ffcfff003c00c3c300ff0cfd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 21806688677
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3233f83fc00c3c3000f00c1
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 23086688677
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3233f83fc00c3c3000f00c1
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 10302688677
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f00fc0ff03f000c3c3033c0ff0
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe033c33233f43fd30c8c3e
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 1294696677
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c100ff303fc00304003c000c300303c0c3003c
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fc0ff430320c33830fd03f070fc133f0403fd
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 2574696677
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030700010030403fc000c0f030000f303fc
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c30320c33803fdc3f04cfc10c3f703fd
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8974696677
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c10c007300100304c03c00ff0f030000c0c030000f0c3fc
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003c3032cc0c830cecc3f403fd0ff073fc10c3f4c3fd
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 10254696677
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c30fd00ff4303200ff000c1000c0f030000f00fc1
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 15374696677
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1cc304c3fccc00400c1000f0c03c000c0c0303c0c003fc
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce300fc3032cc0c830cecc3f403fd0ff073fc10c3f4c3fd
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 16654696677
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc1003040fc10ff0403fc000c0f030000f0c3fc
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30cecc3383032cc3f403fd30ff73032
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 20494696677
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338c03f0c3f403fd0c0c803fc0030430f0000c0f030000f00fc1
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 21774696677
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10c30730c1300f003fc000c0f030000f0c3fc
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff30320c33b30ce00ff4c3fdcff0430fdcc3f43032
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 23054696677
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc8040000eed711747376df751d1c8077dd4cef201df7533bcddb7dd4001c01de2d1d1c8000daccef200036b33b38000180000000006008938000180000800012300075db78b4
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d1c80776edcef201ddbb639db6edbe5de763bb6f940e8b6edbe5de76dbb6f940075db76c503a23bb6f9400200776a58e76000ee7779d8003b9d0000dbb5ce639d8eedbe5
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843997) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xde76dbd73280e8800395e03a2dbd732a39d8ef5ccade763bd732a39db6f5ccade76002f3280e8800bcca8e76002f32a39d8000382cef376ddbb40448000382de760000e080e88ef5cca
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d195db7ab7cee576deaddd190077ab77464000163f3b9000058fcee401deadc0e8b6ed95e8e76dbb657a39d8eed95ede76000e5780e88eed95ede763bb657b79db6ed95e
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447460284766) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000613504749) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb80776dda3bb40018000), (unpackWindows 9 3 5 0x6f3b8e779de5d1c81d1001c02240020000), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843997) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447460284766) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000613504749) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 10270696677
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c0f3f00fcc0ff303c3c0fc300ccc0f030000c030300f0c0f330
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd0c3f400c100f040fc1033f003fc000f00c3c003f00ffc
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc83032030c83c3203ff43ffd0f3f403fd0cff40032
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3fce0003c0c0f0c3383cce0f038330e0fc3833ce
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 1326696677
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f07c3fc00304f0c1000f3c03c000c3c0303c0c003fc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00fcc0c830fecc3fbc3fd0c3f730fd00ff43032
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 2606696677
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030703fcf000400c1000f3003c000c300303c0c003fc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00fc0ff430320c3f830fd03f070fc1f3f0403fd
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 7726696677
noncomputable def c784tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7473b00eed8b4dc73b00eed8b47473b0000048cdc73b0000048c0000e00eed8b47473b00000180dc73b0000018000000000001800112700000180ced2700000180000040000048c
noncomputable def c784tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e7710000accc7473b000778b4dc73b000778b4001d10000accc7473bbb6ed8b4dc73bbb6ed8b47473b6b6ed8b4dc73b6b6ed8b40000ebb6ed8b40000e000778b4
noncomputable def c784tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 61931968692) c784tlll c784tllr
noncomputable def c784tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4000776a57473b000776a50000000eed7110008900003b9d8e76900003b9d001d11ddb4ccc8e7711ddb4ccc8e77100074ccc001d1bb5b4ccc8e771bb5b4ccc0000000003201
noncomputable def c784tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7473bbb6ed6c57473b6b6ed6c5dc73b6b6ed6c50000ebb6ed6c57473b00eed6c5dc73b00eed6c5000001ddad739000006ddad7390000e00eed6c50000e6b6ed6c5
noncomputable def c784tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3878230914725541) c784tlrl c784tlrr
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1997160271052) c784tll c784tlr
noncomputable def c784trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcee391ddadbed03a396ddadbed03a3900003bedcee3900003bed03a391ddadbed8e771bb5b76e5001d11ddb76e5001d1000776e58e771000776e5001d1bb5b76e58e7711ddb76e5
noncomputable def c784trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e771bb5b79b6001d1000779b68e771000779b6001d1bb5b79b68e7690000038203a3900000daa03a3900eedbedcee3900eedbed0008900000382cee3900000daa
noncomputable def c784trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3639630144134125) c784trll c784trlr
noncomputable def c784trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1d1000039decee396ddaddd203a3900eeddd2cee3900eeddd203a391ddaddd2cee391ddaddd28e7711ddb79b603a3900003dd2cee3900003dd203a396ddaddd2
noncomputable def c784trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcee3300eeda5f03a336ddada5fcee336ddada5f03a3300eeda5fcee3300003a5f03a331ddada5f03a330000050fcee330000050f03a3300003a5fcee331ddada5f
noncomputable def c784trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506272331020766) c784trrl c784trrr
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1997660715446) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3878234058839749) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x1ddb7bb5b700077bb6ed6b6ed00eed6ddad1ddad0000300000), (unpackWindows 11 4 5 0xdc73b7473bcee3903a398e771001d10000e8e769000890000400000), c784t⟩
theorem c784tlll_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tlll.values = true := by
  decide +kernel
theorem c784tllr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tllr.values = true := by
  decide +kernel
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 61931968692) c784tlll c784tllr (by decide +kernel) c784tlll_closed c784tllr_closed
theorem c784tlrl_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tlrl.values = true := by
  decide +kernel
theorem c784tlrr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tlrr.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3878230914725541) c784tlrl c784tlrr (by decide +kernel) c784tlrl_closed c784tlrr_closed
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1997160271052) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trll_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trll.values = true := by
  decide +kernel
theorem c784trlr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trlr.values = true := by
  decide +kernel
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3639630144134125) c784trll c784trlr (by decide +kernel) c784trll_closed c784trlr_closed
theorem c784trrl_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trrl.values = true := by
  decide +kernel
theorem c784trrr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trrr.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506272331020766) c784trrl c784trrr (by decide +kernel) c784trrl_closed c784trrr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 3) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1997660715446) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 3) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3878234058839749) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
