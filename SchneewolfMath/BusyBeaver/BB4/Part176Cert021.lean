import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1724M : Machine 4 := unpackMachine4 11688965397
noncomputable def c1724tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26d9eddb764b367b76dd92cd99ddb764002c776dd900046ddb764b366001dc500041ddb7640000000060005580077149b66001dc526d99ddb764
noncomputable def c1724tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd99ddb6b9002c776dae66d980076b9b366001dae66d99ddb6b901560000a066d980002819b67486dd92cd9d21b764002d486dd900000003281
noncomputable def c1724tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3067983716) c1724tlll c1724tllr
noncomputable def c1724tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46dd4cc19b67b7533066d99dd4cc1b366775330400b1dd4cc1b367486dae400b521b6b9b367b76dae400b6ddb6b99b67486dae40041dd4cc1
noncomputable def c1724tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b3c80eedd205b203bb748002800058e6cda000267808c80eedd2002d4853304ab28000382002db7533066d9d214cc1b3674853305b328000382
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082156854465) c1724tlrl c1724tlrr
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669840021177) c1724tll c1724tlr
noncomputable def c1724trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b3680ee9ee059a03ba7b816cba90dd26cf30a4374816cc290dd26cf30dbb74816cc36edd26cf2edbb74816cbb6edd202330dbb749b3cba90dd2
noncomputable def c1724trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b6eb23000a03ba8bc166c2909ee0000ea4100c0001dd48176cdaea427b8166ba909ee059aedba7b9b36c36e9ee059b0dba7b9b36c2909ee
noncomputable def c1724trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870117923310) c1724trll c1724trlr
noncomputable def c1724trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16680eea4f6cdaedba93ecd9d214837002d48520ddb3680eea4fb367b7520dc00b6dd4837b36677520dc00b1dd48379b67b7520de6d9d214837
noncomputable def c1724trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10a42d6c0003b6eb5b00010dbad6c0003a90b5b059aea4293db36c290a4f6cdb0dba93c166c36ea4f6cdaea4293c166c290a4f
noncomputable def c1724trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96296430159) c1724trrl c1724trrr
noncomputable def c1724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669756106807) c1724trl c1724trr
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37777501650) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x521bdbb6776e90a6dd43ba90a41d48436e76dc03b80038000), (unpackWindows 9 3 5 0x16b36736cc166b66d015600200028000), c1724t⟩
theorem c1724tlll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlll.values = true := by
  decide +kernel
theorem c1724tllr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tllr.values = true := by
  decide +kernel
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3067983716) c1724tlll c1724tllr (by decide +kernel) c1724tlll_closed c1724tllr_closed
theorem c1724tlrl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlrl.values = true := by
  decide +kernel
theorem c1724tlrr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlrr.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082156854465) c1724tlrl c1724tlrr (by decide +kernel) c1724tlrl_closed c1724tlrr_closed
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669840021177) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724trll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trll.values = true := by
  decide +kernel
theorem c1724trlr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trlr.values = true := by
  decide +kernel
theorem c1724trl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870117923310) c1724trll c1724trlr (by decide +kernel) c1724trll_closed c1724trlr_closed
theorem c1724trrl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trrl.values = true := by
  decide +kernel
theorem c1724trrr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trrr.values = true := by
  decide +kernel
theorem c1724trr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96296430159) c1724trrl c1724trrr (by decide +kernel) c1724trrl_closed c1724trrr_closed
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669756106807) c1724trl c1724trr (by decide +kernel) c1724trl_closed c1724trr_closed
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37777501650) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 11944965397
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cbfc323ccc4ff31003c4ffcc3c0c4fccc000c0f0cc3cf30fc31
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c3c3e0000c0c0ffcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 12008965397
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c800f10c0c8f331030c4fc313fcc400313cf30ffcc03330003000330f0cc3f330f031
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0c0f0cc3c00030c0f83c3e00c0ff3f2fc3cbfcf20fccbfc320cccbf332ffccbfff2
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 12328965397
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4f3cc0ff30ffcc0f330fccc000c030cc3c33033cc
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c800f13c0cbf0323ccc43f310f0c4fc310ccc4ff31
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc8fcf2ff3c8f3f2ffcc8f0f23cccbf3323fccbf0f2
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f000cc0c33fffc8303e0f0f80c0f
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 12648965397
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cbfc323ccc4ff31003c4ffcc3c0c4fccc000c0f0cc3cf30fc31
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c3c3e000cc0c0ffcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 14120989397
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340f1c3c4c0d3333ccc00c0cf0f3c3c31
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3f30f80feff37032f0cb0fe
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14120997397
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f370f1f0c40f10334c0c3330cf000c0c30f3c3ccc
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffccfcf3ffcfc03fc0ffc323f37fcd30f833f
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 14121029397
noncomputable def c1731tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c00f033c3ff0
noncomputable def c1731tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3fc7ff1f037cf1fcc40f133c43f1
noncomputable def c1731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1731tll c1731tlr
noncomputable def c1731trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3ef0c83320f34fcdff37f32
noncomputable def c1731trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c1731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1731trl c1731trr
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731tll_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tll.values = true := by
  decide +kernel
theorem c1731tlr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tlr.values = true := by
  decide +kernel
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1731tll c1731tlr (by decide +kernel) c1731tll_closed c1731tlr_closed
theorem c1731trl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731trl.values = true := by
  decide +kernel
theorem c1731trr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731trr.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1731trl c1731trr (by decide +kernel) c1731trl_closed c1731trr_closed
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14121053397
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0c8ffdfff4c3e03c7cccf0c7cf000c0cf033303fd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 14121061397
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc320ff4ffdfff4c3e
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14121069397
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0c40f1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfefff7c3230fbcfe
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 14121077397
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cccf0c40f1f3c3c0c00c3c3033c0ccc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3f30f8c3f3ff7ffdf0cbc3f
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 14121101397
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7cccf0c40f13fc3ff000c0cf0f3c0ccc
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccfe3ff833ffff7c32f3f43fd3ff4c3e
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 14121109397
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0fc7c3103c7c3d3330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffe0ff8ffe0cfcc3e33fbc323ff7ffd0fcbcfe
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 15400965397
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ef0c8c3e0cfc0f133c7ccc00c0cccf0c7cf1
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 17064965397
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cbfc323fcc4f0313f0c400f10ff3033cc03f30f0cc000c00c303f330ffcc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03c0c303e0f0f8333f3ffcbf3f20ffc833f23c3c8fcf23cfcbfff2
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 17128965397
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc80c31003c7f0320cf300fcc000c0f0cc03330f031
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00c0c0f030ccfc3ff23c3c8fcf20cfc8303e
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 17896965397
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2003c7f0323c3c80fcc000c0f0cc0cf30f031
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0ff30ccfc0cf30ffc8303e03ccc03f3
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 18024965397
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4ccc00c3030c033ccc
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cffc0330fbc3e300ccc3
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 18152965397
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc330f8cc30cffc3203c70f130c40303333cccf0c703e
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 18344965397
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccbf032ff0c8ff313f0c4f331003c4ffcc3f330f3cc0fc30003003030330c3c330f031
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0c3f0ccfcf3c33c30cfcc33ff0c33030f0f80003fffcbf0f2ff3cbf3f20c0f83f03
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 18472965397
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33c7cf1f0cbc3100c0cccf3300f1
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc30cf8f3efcfbcc3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 18792965397
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f0f8cf30cfc0f1f0cbccc00c0cccf0c4c3e
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 20648965397
noncomputable def c1747tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10dbcdd3734a36f374dcd2edb9dd37340011374dcd000a4dd37340000774dc510db9dd3734000000006000558007714bb62001dc528db9dd3734
noncomputable def c1747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28db9dd36b9bb6e774dae40041dd36b90028774dae50db9dd36b9436e001dae68db80076b901560000a06ed880002810000000ca06edb80076b9
noncomputable def c1747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220099118900) c1747tll c1747tlr
noncomputable def c1747trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14680eebce6dda03baf38002800058e6dda000227808680eebcebb6f374dae4ab280003820029374dae50dbcdd36b9a36f374dae5b128000382
noncomputable def c1747trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ddae9ba77c0003a6ea53021ae9ba77c146ba6e9df0000e9ba88c00280ee9af051ae9baf39b76ba6ebce0000e9b900db7680ee9c7
noncomputable def c1747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36165839822) c1747trl c1747trr
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1155348153) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26e99dd374dc03b80038000), (unpackWindows 12 3 5 0xbb6f46dd0db8014bb62dbb4146810d015600200028000), c1747t⟩
theorem c1747tll_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tll.values = true := by
  decide +kernel
theorem c1747tlr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tlr.values = true := by
  decide +kernel
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220099118900) c1747tll c1747tlr (by decide +kernel) c1747tll_closed c1747tlr_closed
theorem c1747trl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trl.values = true := by
  decide +kernel
theorem c1747trr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trr.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36165839822) c1747trl c1747trr (by decide +kernel) c1747trl_closed c1747trr_closed
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1155348153) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20904965397
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f13c0c4fc313ccc4fccc3cf30f0cc000c00c3003330ffcc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f0c0f83c3e00c0ffcf2fcfcbff32ff0cbf332fc3cbfff2
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 20968965397
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030ccfff0320ccc8303e3c0c40c31000c0f0cc0333000f1
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 21096965397
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c8ff313f0c4f331003c4f3cc3ff300ccc000c0f0cc3f330f031
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f0000c0c0300c0ffff20c0fbfcf2ffccbf0f2fcfc83c3e
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 21352965397
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc033303ccc3ff20f3c833f20c0fbf0323c0c400f100f3000303c3300ccc03f3030f2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 21608965397
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adbcdd3734ab6e774dcd2edb9dd3734016b374dcd00001dd3714000000006000558007714bb62001dc500004dd3714
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6e774dae6edb80076b9016a774dae40004dc928101560000a06ed880002810000000ca06adb80076b9
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220099118900) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5680eebce000a0001639b76800089e000ae9baa98ab28000382016b374dae6adbcdd36b9bb6f374dae5b128000382
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ddae9ba77c002ba6e9d72d5ae9ba77c00280ee9af2d5ae9baf39b76ba6ebce0000e9b920db7680ee9c7
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887236451278) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220048787129) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26e99dd374dc03b80038000), (unpackWindows 9 3 5 0x5db7ab6e02d6ed8b6ed2d5a02ac0028000), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220099118900) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887236451278) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220048787129) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 21736965397
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc333f00ccc0cf300fcc00f1fc0c80ccc000c0f0cc3c0c4303e
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 21800981397
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f03337f0320c0f800f1000c0f0cc3c0c4030d
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 21800989397
noncomputable def c1755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1f0c7fcc30c4f31f333ff03333cf000c0cf03fc0fcc
noncomputable def c1755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370cdfc340cd3334c0df034ff133c7cf1ffc4f0d
noncomputable def c1755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1755tll c1755tlr
noncomputable def c1755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e00fb3f2ffcb03ec3cb332fccb0323f37fcdf0cbcf2
noncomputable def c1755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fcffbffeccff0fef3fbf3eccf8f3e03f83fe
noncomputable def c1755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1755trl c1755trr
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tll_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tll.values = true := by
  decide +kernel
theorem c1755tlr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tlr.values = true := by
  decide +kernel
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1755tll c1755tlr (by decide +kernel) c1755tll_closed c1755tlr_closed
theorem c1755trl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trl.values = true := by
  decide +kernel
theorem c1755trr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trr.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1755trl c1755trr (by decide +kernel) c1755trl_closed c1755trr_closed
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 21800997397
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd3f3c40cf10f3c7fcf13c3c7f031003c7f0cc000c0f0cc3c0c7f0f1
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccffc33f00cfcc33f0ccfc333e3ccf8303eff337f032fc0fbf33e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 21801029397
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c00f03330fcc
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f0d0337ff1f3c43f13fc7c0d
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbf32ff37c320ccbcf2
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 21801053397
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7f313f33fccf0c40f1
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3efff7c3233f7cfd3ff7f32
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ffcfbcfefff8c3f
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 21801061397
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3cf7f3d30f7cf1ffc7c3dfcc7fccf0c7ccc00c0ccc3f300f1
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f8f3efcfbffe30fbcf2ffcbc32f3f7ffdfccbc3e
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 21801069397
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdf0f7cf1ffc7f3dfcc7fccf0c7ccc00c0ccc3f300f1
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffffbf3ef3f833ff0fbff230fbf32fff7c32f3c8f3e
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 21801077397
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfff0320c0f800f1000c0f0cc3c0c40cfd
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 21801101397
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4fcc00c0cccf333fcc
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d0fc7ff1f0f40fd
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1762tll c1762tlr
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbffdf0cbf32ffcbf3e
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 21801109397
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c03f03330fcc
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7f3d0fc7ff1f0f40fd
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83f2f0cbf32f3cbff2
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33fbcfe0ffbffe
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 23080973397
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00d3cfc7f3f1fc3c400f13c3c433f13c0c4f0ccfc330c0f0000c3c030f03c3f031
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33fff3f83cfe3f3f8333ffc3fbf03e3c3fbf0323cc37f30d0c0f80cfe
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 23080981397
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f033f8303ecc0f8ccfeccc34c0f10cc34f031000c0f0cc003c7f032
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 23081029397
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31ff30c31f0c7ccc00c03f03330fcc
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf034f0dfc37ff103c7cf10fc4c0d
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00f8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 23081037397
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c03f03330fcc
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc37ccdff37c0d0fc7ff13034f0d
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3e03cbcf2ffcbc3e
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe00ffc3f
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 23081053397
noncomputable def c1768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc3f33c0cfc30cccf3c03f000c3c30fcc3ff0
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3df3c43f1f0c7f3103c7ff1
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1768tll c1768tlr
noncomputable def c1768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbcf2ffc8c3ef0cbf32f3f4ffdfff40f2
noncomputable def c1768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffe03f8cfef3f8c3f
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tll.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tlr.values = true := by
  decide +kernel
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trl.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trr.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 23081061397
noncomputable def c1769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7fccf0c7ccc00c03f03330fcc
noncomputable def c1769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4f3dfcf4c3df3c43f1ffc7c3d
noncomputable def c1769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1769tll c1769tlr
noncomputable def c1769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c1769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1769trl c1769trr
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tll_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tll.values = true := by
  decide +kernel
theorem c1769tlr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tlr.values = true := by
  decide +kernel
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1769tll c1769tlr (by decide +kernel) c1769tll_closed c1769tlr_closed
theorem c1769trl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trl.values = true := by
  decide +kernel
theorem c1769trr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trr.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1769trl c1769trr (by decide +kernel) c1769trl_closed c1769trr_closed
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 23081069397
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7fccf0c7ccc00c03f03330fcc
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4f3dfcf4c3df3c43f1ffc7c3d
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 23081101397
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c03f03330fcc
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbf323ff7ffdf0c80f2
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfefcf80fe33f8ffe
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 23081109397
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7fccf0c7ccc00c03f03330fcc
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4f3dfcf4c3df3c43f1ffc7c3d
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 23081117397
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c31fcc40f1f330fcc00c03f03333fcc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8ffdfff7c32fcf4cfd30f7c3d3cf7cfd
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ffbf3e03f8cfe30fbc3ef3c83f2ffc8f3e
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fffff833f3cfccff
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 24808965397
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032030c40f31003c40fcc000c0f0cc03330f031
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03c0c03c30ccfc303e0fcc833f20ffc80303
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 25064965397
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33030cc3c330330c000c0300c0f0303f0c
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c8ff31003c4fc313cf30ffcc3c0c4f331
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fbfff20c0fbfcf2fcccbff32fc3cbf3f2
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcfc0c3f033cc03f3000fc033f
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 10280997437
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0c8c3ef3340f13334c32f3f00fc33f0c3c00c3c30f0f3c31
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 20520997437
noncomputable def c1777tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03cfc3f3f003fc3f0f0000c3f0303c3c033f0
noncomputable def c1777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c40ff13c337f0fcfffc3f03c3c3f0f031
noncomputable def c1777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1777tll c1777tlr
noncomputable def c1777trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fefff37f0320c0f83fcd3cf37f3cd03f34ffcd
noncomputable def c1777trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c1777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1777trl c1777trr
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1777t⟩
theorem c1777tll_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tll.values = true := by
  decide +kernel
theorem c1777tlr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tlr.values = true := by
  decide +kernel
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1777tll c1777tlr (by decide +kernel) c1777tll_closed c1777tlr_closed
theorem c1777trl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777trl.values = true := by
  decide +kernel
theorem c1777trr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777trr.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1777trl c1777trr (by decide +kernel) c1777trl_closed c1777trr_closed
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 23080997437
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf230fbc3203c4ccdf334cf2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 1321037437
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf133f30f0f0f3c3000c303003c3cfc
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ff3f8c0f0c3cc3ef0fbccdf034ccdf0c8cfe
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 2601037437
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3ef337c320c3f0f1f0c40f133f0030f0c3c3cf3f0ccd
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 9001037437
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281001ea65ab900548000281001ec9aab900face739a803ea3532760007ce6aae403eaa64e6a000032d97942a5e0002a700548007794000000006012fa800018000013565e500fab2739a8
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e6a63f015201a98fc000326a63f000aa65b308002b26acb2000b39ab2c800029968172a4a0000e08007b273555001f39cd554a9780035550000cb40a040028d4cb25001ea64d554002800048e
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81052289) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14cb4e7364e6a64c6a64e6a64d401a80018000), (unpackWindows 5 3 5 0x152f001e02a40028000), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81052289) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 10281037437
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfc03c3cf000c3c30fcc3ff0
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f130c7c313cc7cf1
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcf2ffc803e00cbc32f334fcdff37f32
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffefcf8cfef3f8c0f
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 15401037437
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4cfc00c3c30f0f3cfc
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e3337ccdf0cbc3e
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 16681037437
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30f833f3cfccf23337ccdf0cbcf2
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 20521037437
noncomputable def c1785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1785tll c1785tlr
noncomputable def c1785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffefcf8cfef3f8c3f
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tll.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tlr.values = true := by
  decide +kernel
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785trl.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 21801037437
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11b44a040028d4db25ccd20000a0400000032810000db44a04a978000a9c9a5e0002a700548007794000000006012fa8000180ccd2001de500548000281
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x333cc6d19d9000adb46d9405cb6d19d9ccf2db4676405cc6d19d99a5e000d55405c8d4d9d99e663536c9733c80039a92a5e000d55733c8d4d9d9
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797133036325) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa6db318b99a9b6cc69e660001238b99806acb69e6601ab2d8a9280003829a4a0000e08b99c6d1b659e66db46d94002c6d1b659e671b46d94002800048e
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cda368cfccf368da33f334806a6bf0172a6da33f33ca9b68cf0000a6da25c0005a36897000b68db318b99da36cc69e6768db318054806a6bf
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721308175558) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797176568677) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb46ca6da368b6d11a9a01a80018000), (unpackWindows 10 3 5 0x333c80b99e665cce697952fccd202a40028000), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797133036325) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721308175558) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797176568677) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 23081037437
noncomputable def c1787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3334c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1787tll c1787tlr
noncomputable def c1787trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1787trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tll.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tlr.values = true := by
  decide +kernel
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787trl.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787trr.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 3881077437
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd30c7c3103c7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e30fbc0ffff70320ff73fd3ff7c32
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 1321117437
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc32c3c4cfdf3f4c3e
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 3881117437
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7c3103c70f133f3cfc00c3c30f0f0c31
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf03fb0fef0c803e30f80cf
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 10281117437
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfc03c3cf000c3c30fcc3ff0
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ff1ffc7c3d33c7cf1f0c7f3103c43f1
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbcf2ffc8c3ef0c8332f3f4ffdfff7f32
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 14121117437
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83ff03c7cfcf0c7c3c00c3c3033f0cfd
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 15401117437
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83ff03c7cfcf0c7c3c00c3c3033f0cfd
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 16681117437
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe30fbc3e33f8cff
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 20521117437
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 23081117437
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7c3d03c43f133f4cfcf3f03f000c3c30f0f3c31
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 232997457
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f8cfef3f80323fc7ff1f037c32
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 552997457
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb003f034c32f0cbc3103c4cfc00c00fcf3f0c0d
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 7721037457
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0c80f1f034c3e30c4cfcf3f0c3c00c003cf0f3c31
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 9001037457
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ff032fc03430320c0f8f031003c4f0fc000c000fc000c4300d
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 10281037457
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3ef0c803ef0fbc3103c7cfc00c0cfc30c7c0d
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 20521037457
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc3ef037c3233f83f1f0c40f133f003003c00fcf3f0c0d
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 21801037457
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2824ba25bc6e00023240003e8f2812a5a0002476376800091d01520000a040000003281000000006000548007694bc6e001db100002e8f281
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de2ba3e976378824ba5d000aba3e974b78ae8fa5d016efa3e346f1bbe8f8d1bc6e092e34405bae8f8d1bc6eba3e344b78824ba5d
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564250833) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de325d2efa3788012bae000b25d2ef8b78c974bbe8de20000e08002800048e2de2fa3e976378be8fa5d2a4a0000e08b788012bae
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6f47d1f1c05bc9747c7bc6f25d1f1c05bd1f47c7000147d1e5c05480125b72de347d2efa378d1f4bbe000125d1e5ef1b80125b7
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757025726) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736688733) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x147d24ba00127d1eba3c1258000), (unpackWindows 7 3 5 0x178dc05bc6f12de202a40028000), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564250833) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757025726) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736688733) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 23081037457
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c03f033f0ffc
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37f0df337c0d0fc7ff13034f0d
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f8f3efcfbff2fcc80f2f3c8c3e
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ff3f8ffefff8c3f
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 7721117457
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333fc32f3c7c3d30f80f1f3f3c31fcf00300cf0f3c33f0cf1
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
