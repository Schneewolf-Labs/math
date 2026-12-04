import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c885M : Machine 4 := unpackMachine4 172991437
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fcc0c40f1c0f0c3c00c0c30f0c00fc
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033f0803ec0f83c2c334ccd330b3c2
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 236991437
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03cf0b0020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 300991437
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f0033f083c2cf0b03ec3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 428991437
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00fcc3f003c00c0c30f0c303c
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033f0803ec0f83c203370cd33373c2
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 492991437
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cfc2c0f83c23334002cf0800d03c70f103f0030f0c0c3cc3f300d
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 556991437
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c033f083c2cf0803ec3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 748991437
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 940991437
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03e30ccfc20f0b3c2ff08ccd03c70f103f0030f0c0c3cc3f3ccd
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 1068991437
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 1132991437
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0fb3c233343c23f080cd03c70f103f0030f0c0c3cc3f30cd
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 188991437
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc33f0b03e0f08ccd000b3c2c3c70fc03c4c3c00c3c3003f300d
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 444991437
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc0cf0f3cfcf0cfc
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333eff343c2c0f83cd03c4ccdf334fcd
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3c33f0ccc3c3f83fecffbcc3
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 508991437
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d03cc400f1003f0033c03cf00331000f033f00ffc0f030000c030300c3c0303c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30c30c03c303ff800fe00ff800c3000f80cc200f080fcd0c33403cd00308c03e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 828991437
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1f0340fc00c3c3030f30fc
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33ccfc2c0083c2cf0bfc2
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1084991437
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33cfccdfff00f133343c2
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 1148991437
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd03c4ffcfff03f1f3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3cff8cf30fcc0fec3f83c23f37fcdc0f83fe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1280199437
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0b00f33343c2cf0b0fc03c4c3c00c3c3003f30f1
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2560199437
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fc00c40f100f0c3c00c0c30f0c00fc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcf08fc2003f0c2c334ccd03083c2
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 3840199437
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c03c3c23334002cf0b0fc03c4c3c00c3c3003f30f1
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 5184199437
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 5312199437
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fcf080020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 5568199437
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c3f0031c0c703c30f3c3000c0c3000f00fc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f3c23f08003c308cc2c334ccd03083c2
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 5632199437
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3f080030f08002c00b3c2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 6208199437
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c03f3c233343c23f0b0fc03c4c3c00c3c3003f30f1
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 7680199437
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c0cd33343c230f00fc00c0c30f0c00f1
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 8982599437
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33100c4c313cf0c3c0cf00fcf3c3f3033c3c3000c0c303cc003c
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf0c3c00fc03f30f0f08fcd0308ccd03c40cd0f340ce
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 10246599437
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0f3800f3008ccd00083c233c40fc03c7c3000c303030f00cd
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 10278599437
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb00f3334c020f080fc03c7c3000c303030f0cf1
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 11712199437
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00fcf0b0020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 11904199437
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f000cccd0f08c0303c4c3c03f3c3000c0c3000f00cd
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 11968199437
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc00c403c00c0c30f0c0c3c
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c3c20334ccd0308003
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 12544199437
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33343c230cc0fc00c3c3030f00f1
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 12608199437
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0f0803330cc0f10334c3c00c3c3003f0ccd
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 15363399437
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fc30c40f100f0c3c00c0c30f0c00fc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f033b0ce00ff3c2c334ccd0f08fc2
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 15369799437
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c40fc00c3c3030f30fc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0cec338fc200083c2cf0800e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15372999437
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0ce00fcfc20f0b3c2033b0f130c40f103f0030f0c0c3cc3f0ccd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 15379399437
noncomputable def c921tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x23ae221800197111a140001c9a221800180031a14000000006001a2400006000c34000120c0018d111a14
noncomputable def c921tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x9d5c29c8ac80c852bc6a9c1a7f2c776b800192bc4e600c363ae3e440019e27424c0c3429646501a7e6b95268
noncomputable def c921tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 839072235076) c921tlll c921tllr
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xc363bb587d859c00556710c35ca9587d0018b2330350001e2726190c34003282530c40054a590000d110a01643c0000a0100000030a0158de9c07f6843395e0cb081ab31d89b4059769c07f50282c0000a0100017110a01
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4592438186736) c921tll c921tlr
noncomputable def c921trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xc870658f39a12f1d3c7015977065a91d58dec4db4e50c36c4d72b10c852c99cd51ab203fa0dda12d5d3c701
noncomputable def c921trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x1a6b9343600013930c021a500052c2e00001850c02b57e9e3a7611ab203fa175a97c2aba78100008850c02
noncomputable def c921trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4619476763997) c921trll c921trlr
noncomputable def c921trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xbb515e0bf9743382a5af276f6b1d8bf3759429c096ff1ab26b96ea71ab32c7baef9d0829ccf17aec80001e179d082abc19e1a50000160fbb515d3817e001b2c75c860c602a578c659429e3b12e6f6b1d3817e0c60296628f
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 12010876385342) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10813654262933) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 2 7 0x3065a78d5e0c7631d3574ec4dcb1e9c04af26b98eb82ab789c2a50a71c9a0a597113444005000c000), (unpackWindows 16 2 7 0x5975bda9d5eed459410ce9d09637aec86ac0c843181a5030d0018000), c921t⟩
theorem c921tlll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlll.values = true := by
  decide +kernel
theorem c921tllr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tllr.values = true := by
  decide +kernel
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 839072235076) c921tlll c921tllr (by decide +kernel) c921tlll_closed c921tllr_closed
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4592438186736) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trll.values = true := by
  decide +kernel
theorem c921trlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trlr.values = true := by
  decide +kernel
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4619476763997) c921trll c921trlr (by decide +kernel) c921trll_closed c921trlr_closed
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trr.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 12010876385342) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10813654262933) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 15395399437
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03fb0fecf08ccd0f08fc203c70fc30c4c3c00c3c3003f30f1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 15401799437
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337c02f3c70f133c4ccd30c40fcc3f3c3000c303030f00f1
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb03fcffbcfe0ff8ffec3fbc3e03fbfc2cf08fc230f8cfe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 15404999437
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c70f103f30fc00c3c3030f0c31
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfec0fcc3f03fb0fecf08fc2ff08cfe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 15411399437
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00ffc03c20c3340fcd303f800fccc0c433f0000c0f0300c0f000f1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 15417799437
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03fb0fecf08ccd0f08fc203c70fc30c4c3c00c3c3003f30f1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 16646599437
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c4c3c00c3030f0c00fc
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0f3b3ce00ff3c23334c020f08fc2
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 16678599437
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c70fc03c4c3c00c3030f0c00fc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3fecffb3c23334c020f08fc2
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 18112199437
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f03fcf0b0020f08fc2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 18368199437
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10037031c3f003103c703c30f3c3000c0c3000f00fc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc003cf08fc2300f0c23308ccd03370cd03083c2
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 20480199437
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3c03f3cfcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0f0b03fc3fc3cd3f34ccd03c43f1f337fcd
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 21766599437
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f33343c20f380f133c4c3c00c3c3003f00cd
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21798599437
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccd0f083fe03f00f100c3c3030f0cf1
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 24704199437
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc0cf0f3cfcf0cfc
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ff343c2330c3cd03c4ccdf334fcd
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f3f0ffc3c0fc0ff
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 24768199437
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100c34033103cf000fc03cc43ff00c0f030f0000c0f0300cfc0033c
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03f0cc03f003fc00c30c30c0cc200f340fcd00f0803c3
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 25344199437
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfccdfff00f133343c2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 25408199437
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd03c4ffcfff03f1f3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffffcf03fc3ffcf30fcc3c23f37fcd33ccff3
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 215437
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf3c3cffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff343c2f3343cd3f37ffc03c43fc33f3cfc3ff0ccd
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 223437
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f1fff00310cc400d
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bfcd03083cd0334ccdf334fcd
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 77031437
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c003f0003cc00f0303cfc0c000f0000c030303c0c300f0
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f10033700f100fc703f1c0ff0c3fc0c3f330fc00ff000f1
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc2c3f0803c2c0f08c3c200c0b03020c33730cd3c334c302
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030f330e0030f00c3c0c38c30e0ff0b3fc200c38330e
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 141031437
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e030cccd00083c203f00f100c3c3030f000d
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 205031437
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30f0800e0c380f13334c3c00c3c3003f0002
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 397031437
noncomputable def c943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00f0f3c0f3000c3c300cc3f30
noncomputable def c943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3f3c30f3c3c3cf00fc
noncomputable def c943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c943tll c943tlr
noncomputable def c943trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340cdfff00f10fc4ccd
noncomputable def c943trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0ff0e0f0830e3c380c3
noncomputable def c943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c943trl c943trr
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tll_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tll.values = true := by
  decide +kernel
theorem c943tlr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tlr.values = true := by
  decide +kernel
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c943tll c943tlr (by decide +kernel) c943tll_closed c943tlr_closed
theorem c943trl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943trl.values = true := by
  decide +kernel
theorem c943trr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943trr.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c943trl c943trr (by decide +kernel) c943trl_closed c943trr_closed
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 589031437
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc0fcf000fc0f0f0fff00c0f0333c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30330c03c303c0c0c0300c0c00c303c3803c200c3833cd0c3343ccd0ff340003
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 717031437
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333343c20c380fc00c3c3030f00f1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1037031437
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffcf3f00fc33f03fc30f0ff0ffc00f000c3c300fc3c3c
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303ccf0efc3b0f30f0bfcd0c083cd3337ccd3f3430e
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1165031437
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333343c20c380fc00c3c3030f00f1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1229031437
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc03c200c3800f3003f000f1000c0f0300c0f030cd
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 93031437
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0fcf0f3f03ffc0303c03cc0f0f0000c0f03000cc0fcf0
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c03c200c380f0e0c33433cd033f000f1033c43fcd
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 413031437
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0333c3cfc0fff00c0f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e0300c3fcd00f08030e0c3343ccd003f00cfc003c433cd
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 541031437
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c0ccf0fff03f3c0f3f00c0f0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c030000803c200c383ccd0cf3400f1003f00cfc0c3343fcd
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 605031437
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0333c3cfc0fff00c0f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0300f08030e03c383ccd0cf3400f1003f00cfc0c3343fcd
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 797031437
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f10fcc400f1033f03f3c003f033310c0f0f3f03ffc0f0f0000c0f0303f3c0333c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f3303f380cce00f380c3300c383fcd00f0830cd0cfc43ff10cf340f0e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 1117031437
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0333c3cfc0fff00c0f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e030cc3fcd00f08030e0c3343ccd003f00cfc003c433cd
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 1245031437
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0303c3cfc0fff00f0f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c3300c380f0e003cc33cd0ff3430cd033f000f10f33403c2
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 237031437
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c40fc00c3c3030f30fc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e300f03e0f0b3c23f0833e
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 429031437
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0cf000c3c3003c3cf0
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3f3cf0f033c3cf00fc
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccdfff00f10fc7ccd
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff3e0f0833e3cf8cc3
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 493031437
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3400d3037c0d3ff3ffc33f3cfc0ff00f1
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83c200f8c3e3f37fcdfc34ccdf334002
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f00cf033cfbf3e300ff03
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 557031437
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc333343c20cf80fc00c3c3030f00f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 749031437
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cf83c20cfbf3e33340fc03c4c3c00c3c30f0f3ccd
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1069031437
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cfbf3e33cc3c203c4ccdf33433e
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1133031437
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff3cfc0ff3ffc03f0c3cf0f00f000c3c300fc0cfc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf33cfbf3ef3cc3020f08fcdf3343cdff3433e
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 189031437
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf000fc3ffc0303c0ccf0f0f03f3c00330000c0f03003cc0f3f0
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30300803c200cf830cd0cf34030d003c40cf103c343fcd
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 253031437
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc30c33403c200cf800fc000c0f0300c0f000f1
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 445031437
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0fff00c0f0333c3c3c0fcf0000c0f03000cc0f3f0
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c03c200cf80f3e0c33433cd033f000f1033c43fcd
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 637031437
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0303c3cfc0fff00f0f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030330c000300cf80f3e0300c33cd0ff3430cd033f000f10f33403c2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 765031437
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0303c0ccf0f3f0000c0f0303c3c0fff0
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc033e03cf83fcd003c430cd0cf3403c2
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 829031437
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc0fcf000fc0f0f0fff00c0f0333c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf303cf800f3030f803c2000f8033e0cf3430cd0f334330d0c0343c0d0fc343fcd
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1213031437
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c3ffc0303c0ccf0fcf0000c0f0303c3c0f3f0
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300f08033e03cf833cd033f000f10c3343fcd
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1277031437
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0303c0ccf03f3c3f3c0f3f0000c0f0303c3c0fff0
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f3e033cc03f30ff3403c2003c430cd0cf34033e
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 1283439437
noncomputable def c971tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0c3cf0f30f000c3c3003c03f0
noncomputable def c971tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c73fc33f3cfc0ff0ffc
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c971tll c971tlr
noncomputable def c971trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf08ccdcfc4ff1ffc7ccd
noncomputable def c971trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3ffce0f3b3ce3f3830f
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tll.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tlr.values = true := by
  decide +kernel
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trl.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trr.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1289839437
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecf08fc2ff08002ffc4ccdf3343c2
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cfcec3383cecf3bfce
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1293039437
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0f03c003f030fc003c0c0f0000c0f030fc0c0303c
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0fce00c3c330f3c33403c200fc433f10c3340fc2
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1299439437
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x133857bbab0c4e0000eac006857bbab001a0000eac1334d7ae5a4c4d35eb96913380003ab0000c000e653134800048c01a60001230d3480001800000000060269480001804cd2000123000375d7994
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x269480759f44cd3baf53b3134eebd4ec4cd23af53b0069d7ae4dc00015ebaf831348ebd4ec4a675eed35129980034d40626000d350d34eebddb834d23af76e26958ebddb89a57baf76e0189d7bb4d4
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3382378740400) c974tll c974tlr
noncomputable def c974trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1299f775ec1062601d7b040037775ec1000c01d7b05334d7bb62dc4d35eed8b52998075ec101a6000d8953348003625c4d2000d89400000032819a53ddd67d000c77759f40001d75ca04069d7bb625
noncomputable def c974trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc01b213c003776c84f4a67ddb209d299806c827062601b209c189f76c8279a53baf5d3a6948ebd74e00303af5d380000ebdc1a00000194c080003ae53020001baf706800c6ebd74e
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105754615489) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3221707252) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ebd1d7b5eefaebf77500eb5eb80018000), (unpackWindows 9 3 5 0x18062694cc069e2694cd334a40030000), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3382378740400) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trl.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trr.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105754615489) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3221707252) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1305839437
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc33f0fcc00f000c3c300cc30f0
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfcf0f0f3cfcf3cfc
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380020c083c2f334fcd3fc7ff13337fcd
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ffce0c3cf0ffc383cef03830e3c38fce
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1315439437
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f0cfc00f000c3c30c3c0c3c
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3cccdf334ff103c43f1ffc43c2
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1318639437
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f0cfc00f000c3c30c3c3c3c
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ffff83fe3ff830fff37ccd3f37ff10fc4ff133343c2
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1321839437
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f03f0cfc00f000c3030f0c30f0
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c978tll c978tlr
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffef3f83fefffbc3ef0083c233343f13fc7ff1f334cfe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1325039437
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f0c0f00c0f000f0000c0f030fc0c300f0
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c3fc003c730fc003f0c0fc0c3f003fc
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c979tll c979tlr
noncomputable def c979trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0803c203f0b30cd0cfc733f10c334f0cd
noncomputable def c979trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f330f0cf3cc30f03ff8cffe00c3c330f
noncomputable def c979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c979trl c979trr
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979trl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trl.values = true := by
  decide +kernel
theorem c979trr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trr.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c979trl c979trr (by decide +kernel) c979trl_closed c979trr_closed
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1331439437
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f0cfc00f000c3c30c3c0c3c
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3cccdf334ff103c43f1ffc43c2
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1334639437
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a239ef2d2d148e7bcb4cc5239ef2d2d174f6d9a8cc5c000e6a00674f6d9a8cc5d3db66a006700039a801a200012300030003894b452000123000000001808a520000600d148000180cc520001232d1700039a8
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca0629cedb38ec3473b6ce3b0d1c80738ec002c01ce3b229c80738ec002db6ce3b2398cf6d4cc05a33db5331398cf6d4cc4e62000d333314b67bcb401a2d9ef2d016880034cc8e62000d3300034f6d8d4
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3097936510132) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b6d4c08068cf6d56500000194c0ad14cf6d5658e63b6cf6e40004f6dad9cc533db5594168edb3db98e6201cf6e40036db3db905a201cf6e7314800352501a2000d4940030073db94e6201cf6e5398edb3db9
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36daa7478e63b6a9c9c003006a74705a3b6a9c9d398806a7278e6201a9c9d398edaa7273472d9edb1800b367b6c68a72d9edb1a29c8e7b6c60000d9eec6800b0e7b6c6347239edb18168806a727
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15186714) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3097879393573) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd9ec73dedb300e73db40018000), (unpackWindows 11 3 5 0x68e629c80168e629cc416880d1cc5368a40030000), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3097936510132) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15186714) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3097879393573) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1337839437
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f0cfc00f000c3c30c3c0c3c
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3cccdf334ff103c43f1ffc43c2
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 2560239437
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cccd0f080fc00c3c3030f00f1
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 3904239437
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c003f0003cc00f0303cfc0c000f0000c030303c0c300f0
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f10033700f100fc703f1c0ff0c3fc0c3f330fc00ff000f1
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc2c3f0803c2c0f08c3c20030b00c20c33730cd3c334c0c2
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3f030f30c3c330fc0c0cc3030ff0b3fc200c0c030f
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 3968239437
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3c0c20334ccd0f08c3c03f3c3000c0c3000f00f1
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 4032239437
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3c0c20334ccd0f08c3c03f3c3000c0c3000f00f1
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 4096239437
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c3c200080c20c0c0cd03f00f100f003030c3c3030f0ccd
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 4224239437
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x649318c62a192480038a8649201c62a19248e318a8019e0001230cc9000048c00000000600cf48000180649200006000030003794
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x678d564ec332401a9390cc90e2a4e4332518a9390cf48e2acd8000d155b6c00032adb7d433d201ab360cf4c62acd8
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 819293616) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67c559525332438c5494cc94631525019e3565494cc900035250000000ca040002adba99019e000d494cc90071525
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66462ab4b000caca98fc066006ab4b019838aad2c066455992a00016dd4c08066000392a019835664a8003006a63f
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27855774956) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2adb8ab235662ab0d568c6238c4038c62a1c5401a80018000), (unpackWindows 5 3 5 0x1992019e03300030000), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 819293616) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27855774956) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
