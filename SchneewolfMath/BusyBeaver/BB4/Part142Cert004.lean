import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c281M : Machine 4 := unpackMachine4 7811155557
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x31070240f89f81f816400087d66d56521941f58c3d3400083137191d000016313708503e20047e0592194000002c3502c8000004010000000031004021981f59b400000000000c00021911f59b4000021f58c4d5000080031191d
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85607d631bc021958c4d07321941f81f58fd940f11f5a2336503e07d688cc021511f58c6f008640003404c00000c41c803000013707200d940f81f81f8a6502c00047c89940f11f81f8a6502c0000200c86500047d62f
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 825689858) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x207e011f81f81f0047cc4dc81f5847d658c4df58c0031000040000c0000), (unpackWindows 6 3 6 0x86486506503d940b000200000), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 825689858) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 7811155577
noncomputable def c282tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f30cfcc33330000c003300ccc00f30
noncomputable def c282tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30304cf0100304cc01030f0cc3c30004c301
noncomputable def c282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c282tlll c282tllr
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0cb30320f0c8ccfd303f40cfd0c0c8cf3d30cf40f3d330f4ccc130f04c03d00cf400fd
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3ccc0f3f03cc30f30030c3cb30f2cfcc83332cccc83f32003cb3c03
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3ccccf00f3cc0cfcfc3c00cf0333f330fcf03c330fcc03c33c3ccf0c300f0f03c3f0f
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282tlll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlll.values = true := by
  decide +kernel
theorem c282tllr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tllr.values = true := by
  decide +kernel
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c282tlll c282tllr (by decide +kernel) c282tlll_closed c282tllr_closed
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 7811155597
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc130304c00133004c301cccc00c3c000c003300ccc0cc3c
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c8c33d033f4ccfd030f4cc3d33304003d300f4033d
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333030030c3c03cf00c3303cccc83003cf0c803320cccb3003
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccfcf30c330fcc30c0cc30f30f330f
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 9110355217
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c303030c0301
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f433d330403dc0f733d
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b00e0c38f3230c8332ccc800e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cf0f033ccc33c0c0c3c30cc0f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 9142355217
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c133c300100c00f0c3c0301
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd0ff73fdc0f433dcf04fc100f733d
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c33eccf8c033cc803e30c8332cccb03e
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033f0cf333cc0fc30ccc33f0cf0f
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 10371155217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d0cf733d03070c100c3001cc0403d
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc30ccc3033cf03ccc8f32300c0c3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14211155277
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33010304f0cfc33001f3c0c0c00c3c30fcc3c0c
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcfd3ff7ffdccf70fd00f703d0cf4cfd
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc033c0c0c33ccbf32f0c8332cccb0f2
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0fcf3f3f0ffc330fff3f
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 14211155337
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd00cf400fd00307300c30004c03d30033f030000333030000c030303c0c0300c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fffc0fc00ffcc0fc0cc30c0fcf03fcc00f303200ccbf0fdcc3f4f0fd0c0c830c3
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 14211155477
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c800c1300f4033d3c0f3f03c000c0303ccc0f0c001
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcc0ff0c3ff30ff0c30c0cc3fc0c80332cc00c00ff
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 14211155537
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fc003f0c0fccc0f33ff00c0f0f03c03fc033f0ccfc3f030000c0f03000fc03ff0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc13fff03ffccfff0c00103ff333fc3cff0c3fc3c3f003fc0cff0cffc
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc80f320c0c80ffd33ff73032fc3f730fd3c3f4c0fd00cf40f3d0c3f4c3fd
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffcc0ffcc3ff33fffc0ff303f3c0fc33c30c30c0cc30ff0c00ff
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 15491155217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32ccf7c3d0cf4f3dc0f70c100f730100c30010304c3d
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfff30f0c3330c0fffc0fc033c0ff32ccc8f32300c0c3
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 16806355217
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c8f0fd0c3f730fdfc3f400c1300f7f030000c0f03030004033d
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc00ff3c0fff03f303ff30030c30f303e00cc8303efc0f80cc3
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 20611155237
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1261295d3586c61284495d8d60000895d3586c2184a574d61b18498125766340000000000c02699e0000151000860495d98d0022112576358
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49848054e851400080031211d21848054e851400000000c40149898012599d189a600011e9458b2000001004885600000b0d
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147497771689588) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2158b000008038562c0004948886260153919a49898054e4669261295d8db8562698001539e4000895d8db852184a57636e14000000310702
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6126153914a6d849b12574d8f0086153914a6d84a10005563b008840003584c885600495d2f4a158012574bc021b12574d8f
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 205637635) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325824809012053) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x494495d00054054e0031000040000c0000), (unpackWindows 14 3 6 0x6269926262189984a10088584980086128562215926122184a158b000200000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147497771689588) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 205637635) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325824809012053) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 20611155257
noncomputable def c294tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x5a75160048db3d6002165801236cf5800021d0048db854087545801236cf5891d5160048db3d60021d50f423a562c0247543d08e958b0091d500123a562c0000000000000c00000000f4236e1205969d40048e958b165a750f423a562c
noncomputable def c294tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x91d5166cf41f5a7169d459b3d07d69c5a751600011f5a7002165800047d69c21d5166cf41f5a70000000f4236e19021d51600011f5a70021658f4236cf5891d5163d08db3d6169d458f4236cf580000081236cd599247545800047d69c
noncomputable def c294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609469806172098392) c294tlll c294tllr
noncomputable def c294tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x247543d08db2cf565a750f4236cb3d0002160048db9cd4091d5001236cb3d5969d40048db2cf4021d50000000b0d0000080000c4747400000000000c4017542c8000000100565a7500000004010000004236e1100400002236e111d1d
noncomputable def c294tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9d45960000049df485965800001277d0002164236cf416400002048db859757545960000049df4021d5108db3d0590247544236cf416565a75048db3d0590087541236cf4164091d5048db3d0590002161236cf416565a75108db3d059
noncomputable def c294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10047756442957) c294tlrl c294tlrr
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 146785108121244) c294tll c294tlr
noncomputable def c294trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x21d50b0000048c8945969c0000123525a75166cf4239e940000000003107020000008db8441c0802165800048e7a521d5166cf4239e9647545800048e7a59d45968db3d09df4021d50f4236cb855a75160001239e96475459b3d08e7a5
noncomputable def c294trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x21d000003504c00087508db854130000006e1107200d45969c0000014135965a7000000504c00002236cf4135a21d50b000000200d45969e36cf4235200021d8db3d08d4800247636cf423525965a78db3d08d4800000000c41c803
noncomputable def c294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1610434615116374866) c294trll c294trlr
noncomputable def c294trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x5a750b6cf423a5bc000021b3d08db770085a7000123a5bc87542db3d08e96f91d50b6cf423a5bd45969d08db3d44391d50b000123a5bd45969c48db3d4430087540001236cbc00247448db3d44300091d4236cf510d69d42c00048e96f
noncomputable def c294trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9d45966cf4236e7c859659b3d08db9f9d45960001236e7c85965800048db9f7545966cf4236e7dd5169e36cf41f8f9d45a78db3d07e3e75169c000011f8f0002190048db361dd5169c000011f8f2165a70000047e3dd5165800048db9f
noncomputable def c294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10012592757623) c294trrl c294trrr
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 116987847715) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2112581452795488125) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x6cf4230001234236e13d08db0048db8db3d04236cf1236cf8db8440000c4000004000003000000), (unpackWindows 19 4 6 0x5965a75165a700002400091d00021d2165969d45967545960085965a751691d51621d5160002165969d402475400875421d50b000008000000), c294t⟩
theorem c294tlll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlll.values = true := by
  decide +kernel
theorem c294tllr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tllr.values = true := by
  decide +kernel
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609469806172098392) c294tlll c294tllr (by decide +kernel) c294tlll_closed c294tllr_closed
theorem c294tlrl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlrl.values = true := by
  decide +kernel
theorem c294tlrr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlrr.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10047756442957) c294tlrl c294tlrr (by decide +kernel) c294tlrl_closed c294tlrr_closed
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 146785108121244) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trll.values = true := by
  decide +kernel
theorem c294trlr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trlr.values = true := by
  decide +kernel
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610434615116374866) c294trll c294trlr (by decide +kernel) c294trll_closed c294trlr_closed
theorem c294trrl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trrl.values = true := by
  decide +kernel
theorem c294trrr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trrr.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10012592757623) c294trrl c294trrr (by decide +kernel) c294trrl_closed c294trrr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 116987847715) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 3) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2112581452795488125) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 20611155337
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33330c3cc3033033f0ccfc00ccccfcc00f300fcc03330000c00330cccc003f0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f4c3fd303f40f3d33cf40cfd00cf40fc1300f400c133f30c00103304c33d
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0c3fc3cf30c0cc30f30c33c30c30c0f32cc00f303233ff4303200ccb30c3
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffcfffc33ffcc3ff3cffccfff3f3f003ff333fcc0fc333f0fcfcc0ff
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 20611155377
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1300f4c00103f30cfcc00304c0cc3333033f0000c003f0ccfc0c3cc
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8333233ff43032cc0c8ccfd30ff4cf3d30cf40f3d303f40ffd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0c33c30f30f3cc3ccf0c30c3cc30f3f3203cc83f32cc00c0cc3
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcf3fc33ffccfff30ff033fc00ffcccff3f3f303fcccff
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 20611155397
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c13330403c100304cfcc30004c0c130f30c0cc3333033f0000c003f0ccfc00fcc
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3332cc0c8033233ff4c3fd03ff43032303f40f3d33cf4033d33f04c03d30cf4ccfd
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c30f30f3cc3cc30f3f030c30c0cc303c0c3303ccc0f3f3203cc83f32cc00c3f03
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffc3fffcf3fc0cff333fc33ff303ff3f3f003ff303f0ff0f3fc3cccff30ff
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 20611155437
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f3f0fc0c3f3f03c303f330fccc0f033f0ccfc3f030000c0f03000fc0f03c
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04c03d30004fffcffff000c10fff00ffc33ff0f3fc0cff333fcfcff33ffc
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb3003cc0c8cffd0c0c8033230ff4f0fdfc3f430fd03cf4c0fdcc3f40ffd
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffcfffc33ff303ff30ffccffcf03ffc0fc3fc30330c33c3cc0fc00ff
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 20611155457
noncomputable def c299tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc0c3f330fc3c3f333f0000c003f00cfc0c0fc
noncomputable def c299tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffc03ff0cffc0fff0f3fc30ff033fcccff3f3fc
noncomputable def c299tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c299tlll c299tllr
noncomputable def c299tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d300f7303d3c0f400c1ffff0c001f00040fc1
noncomputable def c299tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff7f0fd30ff730fd03cf4c0fd0c3f4f0fd
noncomputable def c299tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c299tlrl c299tlrr
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c299tll c299tlr
noncomputable def c299trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032cfff4fffdffff4cffd3cff7f3fd03ff43ffd
noncomputable def c299trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33c00ff0030c30c0f323c0cbf03200ccb3003
noncomputable def c299trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c299trll c299trlr
noncomputable def c299trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff303fc30ffcc3fff03f0ff0f303f3c0fc00ff
noncomputable def c299trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffff3ff0cfff33ff3cffc3fff
noncomputable def c299trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c299trrl c299trrr
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c299t⟩
theorem c299tlll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlll.values = true := by
  decide +kernel
theorem c299tllr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tllr.values = true := by
  decide +kernel
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c299tlll c299tllr (by decide +kernel) c299tlll_closed c299tllr_closed
theorem c299tlrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrl.values = true := by
  decide +kernel
theorem c299tlrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrr.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c299tlrl c299tlrr (by decide +kernel) c299tlrl_closed c299tlrr_closed
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trll.values = true := by
  decide +kernel
theorem c299trlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trlr.values = true := by
  decide +kernel
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c299trll c299trlr (by decide +kernel) c299trll_closed c299trlr_closed
theorem c299trrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrl.values = true := by
  decide +kernel
theorem c299trrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrr.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c299trrl c299trrr (by decide +kernel) c299trrl_closed c299trrr_closed
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 20611155497
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff333f0000c003f00cfc0c0fc
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff4033d003040fc1300f40f3d
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30330c0f320c0cb303200ccb3003
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30ffcc0fc00ff303fc33ff
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 20611155537
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc0ffc33ff0303f333f0000c003f00cfc00ff0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd00cf40f3d303f40fc133ff0c00100304c03d
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3cc00c30c30330c033233ff43032cc0c80f32
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30ffcc0fc00ff303fc33ff
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 20611155577
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc303f003fc30ff00ff00ffc033f0000c003f0ccfc33ff0
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd0c0c803fd30ff40ffd00cf40f3d003040fc1300f4c0fd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc3cc00c30c30330c0ff20ffc833f200cc80f32ccfcb3ff2
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff33ff03ffccfff0c3ff30ffcc0fc00ff303fc33ff
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 20611155597
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30004c3fc03ff0cffcccfc0c0fc000c003f00cfc003fc
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40f3d03f04c03d00cf4c0fd
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c33c3ccf0c0fc3cc00c30c3cc0c8033203cc80cc3
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff0cfff33ff0fffc30ffcc0fc00ff303ff30ff
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21910355217
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c1330700100c303030c3301
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f433d3f0403dc0f733d
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc38c033c0cf3230c8332ccc830e
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff0ff33fcf3f330cfc330fc0ff
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21942355217
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c304cf000c00f0c3c3001
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f433d3f0403dc0f733d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccf8c033c0cf3230c8332ccc833e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff0ff33fcf3f330cfc330fc0ff
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23190355217
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33073c1cc040c1c3073303cc0c3000c30300cc3001
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb3fd30c833203f70fdc0f433dccf43fd
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3cf38c033c0c0cec33830ecfc8ff2cc383ce
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30fcf3f0f0f3c33f0c0ff
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23222355217
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c00730103043f0cfc30f000c00f033c0ff0
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3320ff73fd30cb33d03f703d3f0403d0cf70fd
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0c0c30ffb3fe300f33e03f8ff20fcb3f20cfb0fe
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffcc3f3cff3c3330c3c33f0c0ff
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 198243217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c332003830e0fc00c100c033003c03c1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 201443217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc800e0c380c100c00010c04032
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 207843217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300c3800030030c0332000c000c1000c8000e
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 230251237
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303f03fc000c3cc00f000c0c300cc0cf0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc803e0cf80cd0f300c10f043cd
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 230251257
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3303cc3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c300c833200f830d03343c10c040c100343cd
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 230251457
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33e0330c300d00f340332003f000c1000c0c0300c3c030c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 230259217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf803203343cd0cc800d0c040c133c003030c0f30000430d
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 230267237
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0330c03cd00cc8033e0c03000c1000c0c0300c3c030c1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 230267297
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c80332c0f3700cd00f34c3cdc0304300c0030430f0000c03030cc3c000cd
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3330c3cc30330cc0033030f0cc3003fb033e30cfb003e30cc8003e00cfb00fe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 230267497
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccbc3cdf00c803cdc0337c0cdc0f3700c10c0f000c10c3c000300c0c33030cc3c000cd
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcc3c330fccc33c30f00fe3c00c0cc3f0cf8033ec0cfb003ef0cc8003ef00f800fe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 2790275217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34000d003340001000c030300c3c000c1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0cc30003c000300cc8003e00cf800c3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 4070275217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c003e00cf80cc3000c800cd00f3430f0000c03030003040332
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 5350275217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0330c000f0000c003e00cf800c3000c800cd00f3430f0000c03030003040332
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 7910275217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cf833200f80c30334cf0030433000c0c303cc03cd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 9190275217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343010304cf000c0c303cc0001
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c33e00c833200f80c3
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 10470275217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cf833200f80c30f340c10334f3000c0c3033c0032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 15590275217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230f37003200f3400cdc033703cdc030430010030430f0000c03030cc3c0300d
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ff3330c0cc3c330c3cc33000f033e30cfb003e30cc8003e00cf8c0c3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 16870275217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fcc03f003fc033e0c0fb303e0330f3032cc33403cd0030400303c0c030f00c3340332
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 18150275217
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc0304c0cdf033730f0000c330300c3c000c1
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ec0cc8c332f0ccbc03230f37c3cd300c80332
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33c00c30c33c30fc33e00cfb033e30cf83003
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc303f003fcfcc33330fccc30f30f003f
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
