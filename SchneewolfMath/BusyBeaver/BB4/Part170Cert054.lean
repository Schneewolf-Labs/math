import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3861M : Machine 4 := unpackMachine4 3788909217
noncomputable def c3861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfc0cccf303f403003c4c0e
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  decide +kernel
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 3789077217
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcf103f70fd03c70f100c3030c0c4cf1
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf3f03b03333ccc0f
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 3790677217
noncomputable def c3863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c3863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc0fc0cccf3f3cfc0f
noncomputable def c3863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3863tl c3863tr
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3863t⟩
theorem c3863tl_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tl.values = true := by
  decide +kernel
theorem c3863tr_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tr.values = true := by
  decide +kernel
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3863tl c3863tr (by decide +kernel) c3863tl_closed c3863tr_closed
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 3789093217
noncomputable def c3864tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281ce580077f432ca000028101580077f40b960133fd0ce5804cff40b96001dfd02e59dfbff40b9627abfd0ce589eaff40000013dfc0000000006028530000180650a04f7f0339677effd0
noncomputable def c3864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5c83bfcb1ce7299ff2c400283bfcb1017299ff2c4b9cfdffcb1ce73f7ff2c4b9ca67fcb1ce73d5ff2c405cf57fcb12e73d5ff2c4aca0000ea5cb289efde559428003b99cb280003a9405cfdffcb1
noncomputable def c3864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41677441) c3864tll c3864tlr
noncomputable def c3864trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5c801d67e2e7204cd9fb39c813367e2e73dfbd9f8b9ca7ab67ece729ead9fb39cf7ef67e000a000183b2ca013d5fd650a0000c0a8580009eedce720eff2c40080009eedcb2800267d685b800060e
noncomputable def c3864trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce5800029dc0560009a77650a04ee17f39627bfa3fce58002693cb960000a77000a00276cc000013b817ce5804f68bc0560000483ce7200759f8002813d67e2dd8000120e85b8009db3
noncomputable def c3864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797924513406) c3864trl c3864trr
noncomputable def c3864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797928324273) c3864tl c3864tr
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4f7e04f400e8133efde9eac0048000), (unpackWindows 11 3 5 0x19ce4b9c80b9a16f9653396172c0158ca140028000), c3864t⟩
theorem c3864tll_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864tll.values = true := by
  decide +kernel
theorem c3864tlr_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864tlr.values = true := by
  decide +kernel
theorem c3864tl_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41677441) c3864tll c3864tlr (by decide +kernel) c3864tll_closed c3864tlr_closed
theorem c3864trl_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864trl.values = true := by
  decide +kernel
theorem c3864trr_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864trr.values = true := by
  decide +kernel
theorem c3864tr_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797924513406) c3864trl c3864trr (by decide +kernel) c3864trl_closed c3864trr_closed
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 2) c3864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797928324273) c3864tl c3864tr (by decide +kernel) c3864tl_closed c3864tr_closed
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 3789253217
noncomputable def c3865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c7c3f0c00c4c03100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7cff10ffc73ff103fc70ff1ccfc4f3f1fcfc4cff1
noncomputable def c3865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3865tll c3865tlr
noncomputable def c3865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833ce0c00b3002c00f400fdc03f4300e
noncomputable def c3865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3865trl c3865trr
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3865t⟩
theorem c3865tll_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865tll.values = true := by
  decide +kernel
theorem c3865tlr_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865tlr.values = true := by
  decide +kernel
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3865tll c3865tlr (by decide +kernel) c3865tll_closed c3865tlr_closed
theorem c3865trl_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865trl.values = true := by
  decide +kernel
theorem c3865trr_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865trr.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3865trl c3865trr (by decide +kernel) c3865trl_closed c3865trr_closed
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 2) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 3789413217
noncomputable def c3866tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f10cfc7c3f0c00c400f100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1c00f43ff1cffc4fff1c3fc4cff13cfc7f3f103fc7cff1
noncomputable def c3866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c3866tll c3866tlr
noncomputable def c3866trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833ce300083002c03f40002c0008300e
noncomputable def c3866trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3866trl c3866trr
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3866t⟩
theorem c3866tll_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tll.values = true := by
  decide +kernel
theorem c3866tlr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tlr.values = true := by
  decide +kernel
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c3866tll c3866tlr (by decide +kernel) c3866tll_closed c3866tlr_closed
theorem c3866trl_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866trl.values = true := by
  decide +kernel
theorem c3866trr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866trr.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3866trl c3866trr (by decide +kernel) c3866trl_closed c3866trr_closed
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 3789573217
noncomputable def c3867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7c3f0c00c400f100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7cff10ffc73ff103fc70ff1ccfc4f3f1fcfc4cff1
noncomputable def c3867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3867tll c3867tlr
noncomputable def c3867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bf0ce0cf3b33ce0c008300ec00f400fdc03f4f0ce
noncomputable def c3867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3867trl c3867trr
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3867t⟩
theorem c3867tll_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tll.values = true := by
  decide +kernel
theorem c3867tlr_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tlr.values = true := by
  decide +kernel
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3867tll c3867tlr (by decide +kernel) c3867tll_closed c3867tlr_closed
theorem c3867trl_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867trl.values = true := by
  decide +kernel
theorem c3867trr_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867trr.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3867trl c3867trr (by decide +kernel) c3867trl_closed c3867trr_closed
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 3790053217
noncomputable def c3868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100fc7003130fc3c3f0003c7c0f000fc300f0000c000f0303c303f0
noncomputable def c3868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73ff1c3fc4cff1f3fc4f3f1fcfc433f130fc7c3f1ccfc40ff1
noncomputable def c3868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c3868tll c3868tlr
noncomputable def c3868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf38f0ce0c33b30cefc33b00fd0c00b003dfffc4003d003f4300e
noncomputable def c3868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cff033c03cfc0f3cc00ff003c30f3fcf38c033cc3ccc0cf
noncomputable def c3868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3868trl c3868trr
noncomputable def c3868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3868tl c3868tr
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3868t⟩
theorem c3868tll_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868tll.values = true := by
  decide +kernel
theorem c3868tlr_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868tlr.values = true := by
  decide +kernel
theorem c3868tl_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c3868tll c3868tlr (by decide +kernel) c3868tll_closed c3868tlr_closed
theorem c3868trl_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868trl.values = true := by
  decide +kernel
theorem c3868trr_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868trr.values = true := by
  decide +kernel
theorem c3868tr_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3868trl c3868trr (by decide +kernel) c3868trl_closed c3868trr_closed
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3868tl c3868tr (by decide +kernel) c3868tl_closed c3868tr_closed
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 3790373217
noncomputable def c3869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c7c3f0000c7003100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc7cff10ffc73ff103fc70ff1ccfc4f3f1fcfc4cff1
noncomputable def c3869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3869tll c3869tlr
noncomputable def c3869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce300cc33ceccf38f3ce0c038f0ce003f700fd0c00bf0ce
noncomputable def c3869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cfcc3cc000fc003fc0cf
noncomputable def c3869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3869trl c3869trr
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3869t⟩
theorem c3869tll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tll.values = true := by
  decide +kernel
theorem c3869tlr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tlr.values = true := by
  decide +kernel
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3869tll c3869tlr (by decide +kernel) c3869tll_closed c3869tlr_closed
theorem c3869trl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trl.values = true := by
  decide +kernel
theorem c3869trr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trr.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3869trl c3869trr (by decide +kernel) c3869trl_closed c3869trr_closed
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 3790853217
noncomputable def c3870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f031003c7c3f0c00c4f03100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff13ffc4cff1f3fc43ff1fcfc40ff10cfc733f13cfc70ff1
noncomputable def c3870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3870tll c3870tlr
noncomputable def c3870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833ce0c0cbf032c00f400fdc03f4300e
noncomputable def c3870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3870trl c3870trr
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3870t⟩
theorem c3870tll_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tll.values = true := by
  decide +kernel
theorem c3870tlr_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tlr.values = true := by
  decide +kernel
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3870tll c3870tlr (by decide +kernel) c3870tll_closed c3870tlr_closed
theorem c3870trl_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870trl.values = true := by
  decide +kernel
theorem c3870trr_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870trr.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3870trl c3870trr (by decide +kernel) c3870trl_closed c3870trr_closed
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 3791013217
noncomputable def c3871tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f10cfc7c3f0c00c400f100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc43ff1cffc4fff1c3fc4cff13cfc7f3f103fc7cff1
noncomputable def c3871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c3871tll c3871tlr
noncomputable def c3871trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833ce3c0cbf032003f700fd0c0c8300e
noncomputable def c3871trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3871trl c3871trr
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3871t⟩
theorem c3871tll_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871tll.values = true := by
  decide +kernel
theorem c3871tlr_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871tlr.values = true := by
  decide +kernel
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c3871tll c3871tlr (by decide +kernel) c3871tll_closed c3871tlr_closed
theorem c3871trl_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871trl.values = true := by
  decide +kernel
theorem c3871trr_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871trr.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3871trl c3871trr (by decide +kernel) c3871trl_closed c3871trr_closed
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 2) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 3791173217
noncomputable def c3872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb280000a040000003281ce58004ff40056001dfd0650a0077f60b9677effd0ce59dfbff40b9603abfd000000000600000013dfc0ce580eaff40b960013fd0
noncomputable def c3872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c827fcb12e7209ff2c405cfdffcb12e73f7ff2c739cfdffcb10173d5ff2c4b9cf57fcb1cb280efde54aca0000ea5a16c0003a9739cf57fcb1
noncomputable def c3872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41677441) c3872tll c3872tlr
noncomputable def c3872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e72004d9fb39c801367ece720ead9f8b9cf7ef67ece73dfbd9f99428000382000a000183b2ca00009f5000a0eff2c40080009eedcb2800757f4b9c83ab67e
noncomputable def c3872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb960000a77015800269dc0028009db3ce580efe8ff3960000a4f000004ee05d9428009b1f000a04f59fa85380004830158000120f396001da2f
noncomputable def c3872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830400126) c3872trl c3872trr
noncomputable def c3872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546706082993) c3872tl c3872tr
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x77e04f400e8013efde0eac0048000), (unpackWindows 10 3 5 0x339c973901739653396172c0158ca140028000), c3872t⟩
theorem c3872tll_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872tll.values = true := by
  decide +kernel
theorem c3872tlr_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872tlr.values = true := by
  decide +kernel
theorem c3872tl_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41677441) c3872tll c3872tlr (by decide +kernel) c3872tll_closed c3872tlr_closed
theorem c3872trl_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872trl.values = true := by
  decide +kernel
theorem c3872trr_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872trr.values = true := by
  decide +kernel
theorem c3872tr_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830400126) c3872trl c3872trr (by decide +kernel) c3872trl_closed c3872trr_closed
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 2) c3872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546706082993) c3872tl c3872tr (by decide +kernel) c3872tl_closed c3872tr_closed
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 3791653217
noncomputable def c3873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7c3f0c00c400f100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7cff10ffc73ff103fc70ff1ccfc4f3f1fcfc4cff1
noncomputable def c3873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3873tll c3873tlr
noncomputable def c3873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bf0ce0cf3b33ce0c0c8300ec00f400fdc03f4f0ce
noncomputable def c3873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cff003cc0cf300cc30f3cc3cfc0cf
noncomputable def c3873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3873trl c3873trr
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3873t⟩
theorem c3873tll_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tll.values = true := by
  decide +kernel
theorem c3873tlr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tlr.values = true := by
  decide +kernel
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3873tll c3873tlr (by decide +kernel) c3873tll_closed c3873tlr_closed
theorem c3873trl_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873trl.values = true := by
  decide +kernel
theorem c3873trr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873trr.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3873trl c3873trr (by decide +kernel) c3873trl_closed c3873trr_closed
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 3791813217
noncomputable def c3874tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c7c3f0000c7003100fc303f0000c0c0f0f03c0c3f0
noncomputable def c3874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc7cff10ffc73ff103fc70ff1ccfc4f3f1fcfc4cff1
noncomputable def c3874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3874tll c3874tlr
noncomputable def c3874trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38f0cefc33833ce0c03800ce003f700fd0c0cb00ce
noncomputable def c3874trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3fc0cf00f3f03cf0003fc00f300cc30f3cc3ccc0cf
noncomputable def c3874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3874trl c3874trr
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3874t⟩
theorem c3874tll_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tll.values = true := by
  decide +kernel
theorem c3874tlr_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tlr.values = true := by
  decide +kernel
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3874tll c3874tlr (by decide +kernel) c3874tll_closed c3874tlr_closed
theorem c3874trl_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874trl.values = true := by
  decide +kernel
theorem c3874trr_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874trr.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3874trl c3874trr (by decide +kernel) c3874trl_closed c3874trr_closed
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 3791973217
noncomputable def c3875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100fc7003130fc3c3f0003c7c0f000fc300f0000c000f0303c303f0
noncomputable def c3875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc7cff1c3fc4cff10ffc4f3f1fcfc433f130fc7c3f1ccfc40ff1
noncomputable def c3875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c3875tll c3875tlr
noncomputable def c3875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ce3cf3bf0cecc338f0ce0cf3830320c03800fd000f7003dc03f430ce
noncomputable def c3875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3c03cf3033fc0cfc0f3fc00f0033f30f3300cc30f33003f00cf
noncomputable def c3875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3875trl c3875trr
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3875t⟩
theorem c3875tll_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875tll.values = true := by
  decide +kernel
theorem c3875tlr_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875tlr.values = true := by
  decide +kernel
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c3875tll c3875tlr (by decide +kernel) c3875tll_closed c3875tlr_closed
theorem c3875trl_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875trl.values = true := by
  decide +kernel
theorem c3875trr_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875trr.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3875trl c3875trr (by decide +kernel) c3875trl_closed c3875trr_closed
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 2) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 3789101217
noncomputable def c3876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4ff10fc73f1ffc70f133c403100c303003c7cf1
noncomputable def c3876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3f03333cccce303bc0ef33bcf3
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3876t⟩
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tl.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tr.values = true := by
  decide +kernel
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 3790701217
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fd00f40fd33f4ff10fc73f103c4030f0c0031c3c7ff1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cff3cf00f0f3f0333f3bfce333bffd30c8c0ef338cf3
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 3789909217
noncomputable def c3878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330383fd0f080f100c033003f4f0e
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3878t⟩
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  decide +kernel
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 3791509217
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffd303cb03fd003f700fd03ff400f103fc40ff0000c033f00ffc3003d
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0c3ccc0cf00f3c33ce0ff38cff230fc80ff20c038c033
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 5068965217
noncomputable def c3880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003cc0e00c00f100080ce
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3880t⟩
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  decide +kernel
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 5069125217
noncomputable def c3881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf33cc0cec0cc00f300b0f1000b03100c003103c4c0e
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3881t⟩
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  decide +kernel
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 5069765217
noncomputable def c3882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003cc0e00c00f100080ce
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3882t⟩
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  decide +kernel
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 5069973217
noncomputable def c3883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf033b03333cc00230080f100c00310034c0e
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3883t⟩
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  decide +kernel
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 5070053217
noncomputable def c3884tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadab6aa0aae824daa882ba0936aa3aae824daa882a00936aa3aa8024daa80000000060000036ad1802aa00936aa000e824daa8
noncomputable def c3884tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55a3281eabadab6aa0007024dae00000000ca04aaeb6adaa882a0dab6aa3aa836adaa8003adab6aa20aeb6adaa8
noncomputable def c3884tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732349258408) c3884tlll c3884tllr
noncomputable def c3884tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541556d7b041d549b5ec1575526d7b0405555b5ec15754004bb0405549b5ec1000126d7ae55050012ec10754004bb0550549b5ec1
noncomputable def c3884tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x150549b56f503b00049bd400049b56f5015526d5bd41d500126f5575556d7b040ec0006ee954140049bd55d500126f5
noncomputable def c3884tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 125986102977) c3884tlrl c3884tlrr
noncomputable def c3884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89872021) c3884tll c3884tlr
noncomputable def c3884trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x763a0002469d8d0000302000a0001438002b6ad50e541556d5bd41d555b56f5575526d5bd400055b56f5015556d5bd55d555b56f5
noncomputable def c3884trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ae824d556eaa0093555800e824d5562aba0935558aa8024d556eaa0000252a0ae800094aeaba000252a0a8024d556
noncomputable def c3884trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120414538) c3884trll c3884trlr
noncomputable def c3884trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b0000349c0070009c5e0154000120c00001377172abadab555a0aeb6ad5562aa0dab555a0a836ad556eaa0dab555baaeb6ad556
noncomputable def c3884trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d555b5837575526d60dc05555b5837541556d60dc05549b58375414004a0dc1d500128375754004a0dd50549b5837
noncomputable def c3884trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671128491) c3884trrl c3884trrr
noncomputable def c3884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4032574051670) c3884trl c3884trr
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 125973518069) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156d64da80126d5a09340048000), (unpackWindows 15 3 5 0x1d5760ae955d003a0763aa841502aa000395d503aa541402a80028000), c3884t⟩
theorem c3884tlll_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tlll.values = true := by
  decide +kernel
theorem c3884tllr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tllr.values = true := by
  decide +kernel
theorem c3884tll_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732349258408) c3884tlll c3884tllr (by decide +kernel) c3884tlll_closed c3884tllr_closed
theorem c3884tlrl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tlrl.values = true := by
  decide +kernel
theorem c3884tlrr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tlrr.values = true := by
  decide +kernel
theorem c3884tlr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 125986102977) c3884tlrl c3884tlrr (by decide +kernel) c3884tlrl_closed c3884tlrr_closed
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89872021) c3884tll c3884tlr (by decide +kernel) c3884tll_closed c3884tlr_closed
theorem c3884trll_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trll.values = true := by
  decide +kernel
theorem c3884trlr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trlr.values = true := by
  decide +kernel
theorem c3884trl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120414538) c3884trll c3884trlr (by decide +kernel) c3884trll_closed c3884trlr_closed
theorem c3884trrl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trrl.values = true := by
  decide +kernel
theorem c3884trrr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trrr.values = true := by
  decide +kernel
theorem c3884trr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671128491) c3884trrl c3884trrr (by decide +kernel) c3884trrl_closed c3884trrr_closed
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4032574051670) c3884trl c3884trr (by decide +kernel) c3884trl_closed c3884trr_closed
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 125973518069) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 5070581217
noncomputable def c3885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c3885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf33cc00f0f3c0ce00c8c32303b033
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3885t⟩
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tl.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tr.values = true := by
  decide +kernel
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 5070589217
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800e30380cd00c0c3003c4032
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 5070597217
noncomputable def c3887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3c0cec0cccf3033403200c0c3003c4c0e
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3887t⟩
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  decide +kernel
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 5070613217
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33803ce00038300e0cc380cf1003340330000c03030003c40032
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03fcc000f0033c30f300fcc00f3000ccc033303cc33f3
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 5070629217
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383cd00c83323fc00f100c0c3033c00cd
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cfc0cc0f303383ce00cccf3
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 5070637217
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2529483000a000143800600099460154000120d92a000371d0000000060254380001800000000ca0592a0000382
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32401baf4c0003af1bb30018375e32c0c90000a2700011ba520c0005e37483000004c585c00280098ab
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97686659) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1b8dd775e201ba374dd294a5200240018000), (unpackWindows 5 3 5 0x3254032400300028000), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97686659) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 5070661217
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf003c3cfcf3f03333cc0cef0c8c0ec33bcf3
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 5070669217
noncomputable def c3892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3c0cec0cccf303f403200c0c3003c4c0e
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3892t⟩
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  decide +kernel
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 5070677217
noncomputable def c3893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3cc0f0f3ccf3033b033003f032c3f4032c3c403030c00f103f4c0e
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3893t⟩
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  decide +kernel
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 5070693217
noncomputable def c3894tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c3894tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f73ff133fc7cff10ffc4fff1
noncomputable def c3894tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c3894tlll c3894tllr
noncomputable def c3894tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ce00f3b03ce30f3800ce0003b000e0c03b00ce
noncomputable def c3894tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38cfcef3f380fceccf38f3cefcf3b0fce
noncomputable def c3894tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3894tlrl c3894tlrr
noncomputable def c3894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3894tll c3894tlr
noncomputable def c3894trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c03cc30f3cc3ccc0333ff3bffce000cc00f3
noncomputable def c3894trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcfcff30ffcf0ff330fcfc3f303fcccff3
noncomputable def c3894trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c3894trll c3894trlr
noncomputable def c3894trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cff033c03cfc0f3f00cffffcc000f0033cc0cf
noncomputable def c3894trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c3894trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c3894trrl c3894trrr
noncomputable def c3894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c3894trl c3894trr
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3894t⟩
theorem c3894tlll_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tlll.values = true := by
  decide +kernel
theorem c3894tllr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tllr.values = true := by
  decide +kernel
theorem c3894tll_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c3894tlll c3894tllr (by decide +kernel) c3894tlll_closed c3894tllr_closed
theorem c3894tlrl_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tlrl.values = true := by
  decide +kernel
theorem c3894tlrr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tlrr.values = true := by
  decide +kernel
theorem c3894tlr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3894tlrl c3894tlrr (by decide +kernel) c3894tlrl_closed c3894tlrr_closed
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3894tll c3894tlr (by decide +kernel) c3894tll_closed c3894tlr_closed
theorem c3894trll_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trll.values = true := by
  decide +kernel
theorem c3894trlr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trlr.values = true := by
  decide +kernel
theorem c3894trl_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c3894trll c3894trlr (by decide +kernel) c3894trll_closed c3894trlr_closed
theorem c3894trrl_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trrl.values = true := by
  decide +kernel
theorem c3894trrr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trrr.values = true := by
  decide +kernel
theorem c3894trr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c3894trrl c3894trrr (by decide +kernel) c3894trrl_closed c3894trrr_closed
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c3894trl c3894trr (by decide +kernel) c3894trl_closed c3894trr_closed
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 5070701217
noncomputable def c3895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c0effc40fdc3f43f1cfc40f100c0c30c3c4ff1
noncomputable def c3895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3ccf3f3cfccec338ccec0cc00f
noncomputable def c3895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3895tl c3895tr
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3895t⟩
theorem c3895tl_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tl.values = true := by
  decide +kernel
theorem c3895tr_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tr.values = true := by
  decide +kernel
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3895tl c3895tr (by decide +kernel) c3895tl_closed c3895tr_closed
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 5070717217
noncomputable def c3896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800e30380fd00c0c3003c4032
noncomputable def c3896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c3896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3896tl c3896tr
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896tl_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tl.values = true := by
  decide +kernel
theorem c3896tr_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tr.values = true := by
  decide +kernel
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3896tl c3896tr (by decide +kernel) c3896tl_closed c3896tr_closed
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 5070725217
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce00cbc3230380f100c0c31f0c70f1
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c00fc0cccf3f3cc3cf
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 5071365217
noncomputable def c3898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ce3fc7ff100cb0f10fc70f000c00f003c73f1
noncomputable def c3898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cf33cfcf3333bccec0cc00f
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3898t⟩
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tl.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tr.values = true := by
  decide +kernel
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 8908805217
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cccf3cfccf0ec0cc0f100c0330303b333
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 10188965237
noncomputable def c3900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff31003c73f31f3cc43f313fcc40f31c3cc4c0cc000c3000cf0330cf31
noncomputable def c3900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cfcc3cc03cfc0f3c300e300ccf3c20cf0b33c2fcf0830f3
noncomputable def c3900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3900tl c3900tr
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3900t⟩
theorem c3900tl_closed : every (GhostNGram.checkLocal c3900M c3900S 2) c3900tl.values = true := by
  decide +kernel
theorem c3900tr_closed : every (GhostNGram.checkLocal c3900M c3900S 2) c3900tr.values = true := by
  decide +kernel
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 2) c3900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3900tl c3900tr (by decide +kernel) c3900tl_closed c3900tr_closed
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 10188965277
noncomputable def c3901tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x2594050169781a0000034c65780d80000025a64000000000003140400000193d54050100016000964f6951a5d38002593da540000000000000c01781a1800000030081a5e00000006890000580000025a64
noncomputable def c3901tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x16068000965c3e5d381a00025970f9781a4c000000a0e00581a000000709a036068000001c264e069764f5504e05a5e06800000060200581a00025e5dc574e06800097977116069764f5504e04000014000000a0e
noncomputable def c3901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2335529823794105705) c3901tll c3901tlr
noncomputable def c3901trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x964f55017000000000259405e06932800000090316069c000000240cd81a7000000090316069700000981e9381a5c00002607a81a5d32593d5810800001400096604269780d0002598108000528000000903
noncomputable def c3901trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1402593d58369780d00964f560d780d80000964f6b00581a00000965ce03606800002597316069c000009799d381a70000025e675e069300000964ae069780964f5503769781a000259413c000580000964f6b
noncomputable def c3901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1374389688619) c3901trl c3901trr
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1414738042946) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 6 0x2592593d500964f000009000000), (unpackWindows 15 4 6 0x81a5e06974e05e036000016069781a5d381a80d81a00581a4e06971606975e069381a5d369780d000005000000), c3901t⟩
theorem c3901tll_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901tll.values = true := by
  decide +kernel
theorem c3901tlr_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901tlr.values = true := by
  decide +kernel
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2335529823794105705) c3901tll c3901tlr (by decide +kernel) c3901tll_closed c3901tlr_closed
theorem c3901trl_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901trl.values = true := by
  decide +kernel
theorem c3901trr_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901trr.values = true := by
  decide +kernel
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1374389688619) c3901trl c3901trr (by decide +kernel) c3901trl_closed c3901trr_closed
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 3) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1414738042946) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 10188965397
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f13308fc2c3333cc00c300ccc30331
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f33fcc0cf3ccf0f3c0ccc33cccccf3
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 10188965477
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf08ff31ffcc400f103cc43f31000c0c0fcf03f33f31
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcc3cc03cf30f3cc033fcf08300ecc03830f3
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 2) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 2) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 2) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 10188965577
noncomputable def c3904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3cf3f08c0ec0cc33103c70fc00c303ccff0cc2
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  decide +kernel
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 10188965597
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3f0333f08c0e33cc33103c70fc00c303ccff0cc2
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 10189173217
noncomputable def c3906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdcf3700dcc340cd3cc033100c0c300cc00f1
noncomputable def c3906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf3333f08c0e3c3b0f3
noncomputable def c3906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3906tl c3906tr
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906tl_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tl.values = true := by
  decide +kernel
theorem c3906tr_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tr.values = true := by
  decide +kernel
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3906tl c3906tr (by decide +kernel) c3906tl_closed c3906tr_closed
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 10189285217
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300080002c000800f13fcc7ff31c03c43f3133cc7cf3103cc40030300c7c031c3cc73f31
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cfc0f3cc3cfc003c30f3cc3cc03cff0338300e30338f3c20cf0b33c2fcf08c033
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 10189765257
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c733130c43313cc4031cc30f0c3030030003300c0c33031
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf33ccfcec0cf00f3038fc2ff08cc2300bc02f308cce
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 10189765277
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20308cc20f0833100c03300c300f1
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33c3b033cccccf3
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 10189765297
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cfc0cc0f333cccc23f0833100c030c03c4c0e
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 10189765337
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038cc23f0833100c030c03c4f0e
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 10189765357
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4c023c0803100c000c0c30331
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3333038f0ec0cf0f3
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 10189765377
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e3308fc203c40300c303310008f0e
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 10189765397
noncomputable def c3914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f08c0e3c380f100c030c0cc4cc2
noncomputable def c3914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcccf3cccc0f3c3cc3f3
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tl.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tr.values = true := by
  decide +kernel
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 10189765457
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f03103cc40f3c000c0f03cfc0f0f031
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30f3f003cf0cefc00833c20c038c033
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 10189765477
noncomputable def c3916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf303c4cc200c033c0cc4fc2
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  decide +kernel
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 10189765497
noncomputable def c3917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3cc0ec0cccf303c4cc200c033c0cc4fc2
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  decide +kernel
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 10189765537
noncomputable def c3918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30bf0233083f13cc40f1f008c313cf00fc30f003003c03f00cf0331
noncomputable def c3918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fcfccff3cc3f0f3c0cf333333bfc23038f0e3f38cf3
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tl.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tr.values = true := by
  decide +kernel
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 10189765557
noncomputable def c3919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038cc23f0833100c033c03c4f0e
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  decide +kernel
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 10189765577
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f080c2330833100c03300cf00f1
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33c3b033cccccf3
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 10189765597
noncomputable def c3921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38fc230380f100c033c0cc4cc2
noncomputable def c3921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcccf3cccc0f3c3cc3f3
noncomputable def c3921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3921tl c3921tr
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921tl_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tl.values = true := by
  decide +kernel
theorem c3921tr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tr.values = true := by
  decide +kernel
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3921tl c3921tr (by decide +kernel) c3921tl_closed c3921tr_closed
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 10189973217
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038cc23f080f100c03310c34f0e
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 10190085217
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cfc0cc0f333ccfc230380f100c0331330830e
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 10190245217
noncomputable def c3924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3c08cc23f080f100c00310cc4c02
noncomputable def c3924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcc00f0c3ccf3c0cf333c3cf3f3
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  decide +kernel
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 10190565237
noncomputable def c3925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103cc4ff31ffcc4f0cc000c30030f0033f0cc
noncomputable def c3925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf0c3cf30f300f3f300e0cfcbf3f20c038c033
noncomputable def c3925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c3925tl c3925tr
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3925t⟩
theorem c3925tl_closed : every (GhostNGram.checkLocal c3925M c3925S 2) c3925tl.values = true := by
  decide +kernel
theorem c3925tr_closed : every (GhostNGram.checkLocal c3925M c3925S 2) c3925tr.values = true := by
  decide +kernel
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 2) c3925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c3925tl c3925tr (by decide +kernel) c3925tl_closed c3925tr_closed
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 10190565337
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cccff30331f030f0c00c000c3033f0c
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf3333fc8c0e3c3b0f3
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 10190565377
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f33c3b03333ccff203c4cf2ff30030f033ccc0cc4c0e
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 10190565537
noncomputable def c3928tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f310ccc40f313fff00ffc0fff3fffc3cff3f0fc0cff3f03c000c00ff03c3f3f3fc
noncomputable def c3928tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf00f3cc3cf0c3cc3fce300ccc0cf0c0383ff23ffc833f203fc4f0f23cfc833ce
noncomputable def c3928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3928tl c3928tr
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3928t⟩
theorem c3928tl_closed : every (GhostNGram.checkLocal c3928M c3928S 2) c3928tl.values = true := by
  decide +kernel
theorem c3928tr_closed : every (GhostNGram.checkLocal c3928M c3928S 2) c3928tr.values = true := by
  decide +kernel
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 2) c3928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3928tl c3928tr (by decide +kernel) c3928tl_closed c3928tr_closed
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 10190885217
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00f00f3cc0330c038f0ce0c3cc00f1fc0cbf031000c0f03103cc433f2
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 2) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 10191365237
noncomputable def c3930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3cf3fc8c0ec0cc33103c40cc00c000c0f30cf2
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  decide +kernel
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 10191365277
noncomputable def c3931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38c3233c8ff200c433100c00cc0f300f1
noncomputable def c3931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cfc0cc0f303383ce00cccf3
noncomputable def c3931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3931tl c3931tr
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3931t⟩
theorem c3931tl_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931tl.values = true := by
  decide +kernel
theorem c3931tr_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931tr.values = true := by
  decide +kernel
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3931tl c3931tr (by decide +kernel) c3931tl_closed c3931tr_closed
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 10191365297
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc0ec0cccf303c4cf200c03cc0cc4ff2
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 10191365337
noncomputable def c3933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e33c8ff20cc40300cc03cc03c4f0e
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  decide +kernel
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 10191365357
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf303c4cf200c03cc0cc4ff2
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 10191365377
noncomputable def c3935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc43cc00c00f03330fcc
noncomputable def c3935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf320fc7c320cc8cf2
noncomputable def c3935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3935tll c3935tlr
noncomputable def c3935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303ccfce0c38f0e333b033
noncomputable def c3935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f0fcf3f33fcf30f
noncomputable def c3935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3935trl c3935trr
noncomputable def c3935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3935tl c3935tr
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935tll_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tll.values = true := by
  decide +kernel
theorem c3935tlr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tlr.values = true := by
  decide +kernel
theorem c3935tl_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3935tll c3935tlr (by decide +kernel) c3935tll_closed c3935tlr_closed
theorem c3935trl_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935trl.values = true := by
  decide +kernel
theorem c3935trr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935trr.values = true := by
  decide +kernel
theorem c3935tr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3935trl c3935trr (by decide +kernel) c3935trl_closed c3935trr_closed
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3935tl c3935tr (by decide +kernel) c3935tl_closed c3935tr_closed
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 10191365397
noncomputable def c3936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fc8c0e3c380f100c03cc0cc4cf2
noncomputable def c3936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcccf3cccc0f3c3cc3f3
noncomputable def c3936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3936tl c3936tr
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936tl_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tl.values = true := by
  decide +kernel
theorem c3936tr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tr.values = true := by
  decide +kernel
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3936tl c3936tr (by decide +kernel) c3936tl_closed c3936tr_closed
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 10191365537
noncomputable def c3937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf23cc40f10fc4ffc30c4cfc00c03f00ff0331
noncomputable def c3937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ccf3c03f0cf3338fce3fcbff2303b033
noncomputable def c3937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3937tl c3937tr
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937tl_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tl.values = true := by
  decide +kernel
theorem c3937tr_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tr.values = true := by
  decide +kernel
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3937tl c3937tr (by decide +kernel) c3937tl_closed c3937tr_closed
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
