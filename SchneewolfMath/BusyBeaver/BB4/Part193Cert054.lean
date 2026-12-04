import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5866M : Machine 4 := unpackMachine4 15374671557
noncomputable def c5866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30c40f100c0cfcf3f30f1
noncomputable def c5866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c5866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5866tl c5866tr
noncomputable def c5866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5866t⟩
theorem c5866tl_closed : every (GhostNGram.checkLocal c5866M c5866S 1) c5866tl.values = true := by
  decide +kernel
theorem c5866tr_closed : every (GhostNGram.checkLocal c5866M c5866S 1) c5866tr.values = true := by
  decide +kernel
theorem c5866t_closed : every (GhostNGram.checkLocal c5866M c5866S 1) c5866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5866tl c5866tr (by decide +kernel) c5866tl_closed c5866tr_closed
noncomputable def c5866 : VerifiedNonhalting4 := ⟨c5866M,
  GhostNGram.check_neverHalts c5866M c5866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5866t_closed)⟩
noncomputable def c5867M : Machine 4 := unpackMachine4 20494671557
noncomputable def c5867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f233380f100c0cf033f03fd
noncomputable def c5867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5867t⟩
theorem c5867t_closed : every (GhostNGram.checkLocal c5867M c5867S 1) c5867t.values = true := by
  decide +kernel
noncomputable def c5867 : VerifiedNonhalting4 := ⟨c5867M,
  GhostNGram.check_neverHalts c5867M c5867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5867t_closed)⟩
noncomputable def c5868M : Machine 4 := unpackMachine4 21774671557
noncomputable def c5868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f13fc40f100c0cfc3ff0cf1
noncomputable def c5868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f33383ce3f380ff
noncomputable def c5868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5868tl c5868tr
noncomputable def c5868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5868t⟩
theorem c5868tl_closed : every (GhostNGram.checkLocal c5868M c5868S 1) c5868tl.values = true := by
  decide +kernel
theorem c5868tr_closed : every (GhostNGram.checkLocal c5868M c5868S 1) c5868tr.values = true := by
  decide +kernel
theorem c5868t_closed : every (GhostNGram.checkLocal c5868M c5868S 1) c5868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5868tl c5868tr (by decide +kernel) c5868tl_closed c5868tr_closed
noncomputable def c5868 : VerifiedNonhalting4 := ⟨c5868M,
  GhostNGram.check_neverHalts c5868M c5868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5868t_closed)⟩
noncomputable def c5869M : Machine 4 := unpackMachine4 1326671557
noncomputable def c5869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cffe33f83fefff83fd33c7cf133f0030c0c303c03c43f2
noncomputable def c5869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5869t⟩
theorem c5869t_closed : every (GhostNGram.checkLocal c5869M c5869S 1) c5869t.values = true := by
  decide +kernel
noncomputable def c5869 : VerifiedNonhalting4 := ⟨c5869M,
  GhostNGram.check_neverHalts c5869M c5869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5869t_closed)⟩
noncomputable def c5870M : Machine 4 := unpackMachine4 15406671557
noncomputable def c5870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c0cfcf0c43fd
noncomputable def c5870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5870t⟩
theorem c5870t_closed : every (GhostNGram.checkLocal c5870M c5870S 1) c5870t.values = true := by
  decide +kernel
noncomputable def c5870 : VerifiedNonhalting4 := ⟨c5870M,
  GhostNGram.check_neverHalts c5870M c5870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5870t_closed)⟩
noncomputable def c5871M : Machine 4 := unpackMachine4 20526671557
noncomputable def c5871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f03fd
noncomputable def c5871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5871t⟩
theorem c5871t_closed : every (GhostNGram.checkLocal c5871M c5871S 1) c5871t.values = true := by
  decide +kernel
noncomputable def c5871 : VerifiedNonhalting4 := ⟨c5871M,
  GhostNGram.check_neverHalts c5871M c5871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5871t_closed)⟩
noncomputable def c5872M : Machine 4 := unpackMachine4 23086671557
noncomputable def c5872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f03fd
noncomputable def c5872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5872t⟩
theorem c5872t_closed : every (GhostNGram.checkLocal c5872M c5872S 1) c5872t.values = true := by
  decide +kernel
noncomputable def c5872 : VerifiedNonhalting4 := ⟨c5872M,
  GhostNGram.check_neverHalts c5872M c5872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5872t_closed)⟩
noncomputable def c5873M : Machine 4 := unpackMachine4 1288279557
noncomputable def c5873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0ff43f20f380f133c703c00c303033f00fd
noncomputable def c5873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5873t⟩
theorem c5873t_closed : every (GhostNGram.checkLocal c5873M c5873S 1) c5873t.values = true := by
  decide +kernel
noncomputable def c5873 : VerifiedNonhalting4 := ⟨c5873M,
  GhostNGram.check_neverHalts c5873M c5873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5873t_closed)⟩
noncomputable def c5874M : Machine 4 := unpackMachine4 1304279557
noncomputable def c5874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc3ff30fcccf0f3c33f33f0c0f333000c3030c3c0c3c
noncomputable def c5874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f38c0f3c3c3fd03c8ff103c4cf103f43f2
noncomputable def c5874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c5874tl c5874tr
noncomputable def c5874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5874t⟩
theorem c5874tl_closed : every (GhostNGram.checkLocal c5874M c5874S 1) c5874tl.values = true := by
  decide +kernel
theorem c5874tr_closed : every (GhostNGram.checkLocal c5874M c5874S 1) c5874tr.values = true := by
  decide +kernel
theorem c5874t_closed : every (GhostNGram.checkLocal c5874M c5874S 1) c5874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c5874tl c5874tr (by decide +kernel) c5874tl_closed c5874tr_closed
noncomputable def c5874 : VerifiedNonhalting4 := ⟨c5874M,
  GhostNGram.check_neverHalts c5874M c5874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5874t_closed)⟩
noncomputable def c5875M : Machine 4 := unpackMachine4 1320279557
noncomputable def c5875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fffef03c3fe0ff43f23ff8cfd33c7cf133f0030c0c303c03c7cfd
noncomputable def c5875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5875t⟩
theorem c5875t_closed : every (GhostNGram.checkLocal c5875M c5875S 1) c5875t.values = true := by
  decide +kernel
noncomputable def c5875 : VerifiedNonhalting4 := ⟨c5875M,
  GhostNGram.check_neverHalts c5875M c5875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5875t_closed)⟩
noncomputable def c5876M : Machine 4 := unpackMachine4 2753879557
noncomputable def c5876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f703d03f4cfd03c7cfcc0c7c3c00c0c3033f30f1
noncomputable def c5876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fff2300fc0fcfcbcf20fcb0323ff7ffd33c8ff2
noncomputable def c5876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5876tl c5876tr
noncomputable def c5876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5876t⟩
theorem c5876tl_closed : every (GhostNGram.checkLocal c5876M c5876S 1) c5876tl.values = true := by
  decide +kernel
theorem c5876tr_closed : every (GhostNGram.checkLocal c5876M c5876S 1) c5876tr.values = true := by
  decide +kernel
theorem c5876t_closed : every (GhostNGram.checkLocal c5876M c5876S 1) c5876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5876tl c5876tr (by decide +kernel) c5876tl_closed c5876tr_closed
noncomputable def c5876 : VerifiedNonhalting4 := ⟨c5876M,
  GhostNGram.check_neverHalts c5876M c5876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5876t_closed)⟩
noncomputable def c5877M : Machine 4 := unpackMachine4 3393879557
noncomputable def c5877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfdc3c703df3f7cfcc0c7c3c00c3c3033f00f1
noncomputable def c5877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffc8c33f03c3f2cfc8cf2fff7c32f3c8ff2
noncomputable def c5877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5877tl c5877tr
noncomputable def c5877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5877t⟩
theorem c5877tl_closed : every (GhostNGram.checkLocal c5877M c5877S 1) c5877tl.values = true := by
  decide +kernel
theorem c5877tr_closed : every (GhostNGram.checkLocal c5877M c5877S 1) c5877tr.values = true := by
  decide +kernel
theorem c5877t_closed : every (GhostNGram.checkLocal c5877M c5877S 1) c5877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5877tl c5877tr (by decide +kernel) c5877tl_closed c5877tr_closed
noncomputable def c5877 : VerifiedNonhalting4 := ⟨c5877M,
  GhostNGram.check_neverHalts c5877M c5877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5877t_closed)⟩
noncomputable def c5878M : Machine 4 := unpackMachine4 3848279557
noncomputable def c5878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3c40fdc3f7cfc00c4c3c00c0c3033f00f1
noncomputable def c5878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffcb00e303c3f2cfc80f2fff7032c3c8ff2
noncomputable def c5878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5878tl c5878tr
noncomputable def c5878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5878t⟩
theorem c5878tl_closed : every (GhostNGram.checkLocal c5878M c5878S 1) c5878tl.values = true := by
  decide +kernel
theorem c5878tr_closed : every (GhostNGram.checkLocal c5878M c5878S 1) c5878tr.values = true := by
  decide +kernel
theorem c5878t_closed : every (GhostNGram.checkLocal c5878M c5878S 1) c5878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5878tl c5878tr (by decide +kernel) c5878tl_closed c5878tr_closed
noncomputable def c5878 : VerifiedNonhalting4 := ⟨c5878M,
  GhostNGram.check_neverHalts c5878M c5878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5878t_closed)⟩
noncomputable def c5879M : Machine 4 := unpackMachine4 3864279557
noncomputable def c5879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c0c3f3303ccf0f0333ccccc330f0000c33030cf0c33cf0
noncomputable def c5879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f73331003c4c0fdcf0c403310c0c730310f0c43331
noncomputable def c5879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c5879tll c5879tlr
noncomputable def c5879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0e30c38ccf200fc8c00e30cc8c0f230ff4c032330c80cf2
noncomputable def c5879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfcf33f330f0c33f30cfcc03f3c0f303380cce33338330f
noncomputable def c5879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c5879trl c5879trr
noncomputable def c5879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c5879tl c5879tr
noncomputable def c5879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c5879t⟩
theorem c5879tll_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879tll.values = true := by
  decide +kernel
theorem c5879tlr_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879tlr.values = true := by
  decide +kernel
theorem c5879tl_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c5879tll c5879tlr (by decide +kernel) c5879tll_closed c5879tlr_closed
theorem c5879trl_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879trl.values = true := by
  decide +kernel
theorem c5879trr_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879trr.values = true := by
  decide +kernel
theorem c5879tr_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c5879trl c5879trr (by decide +kernel) c5879trl_closed c5879trr_closed
theorem c5879t_closed : every (GhostNGram.checkLocal c5879M c5879S 2) c5879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c5879tl c5879tr (by decide +kernel) c5879tl_closed c5879tr_closed
noncomputable def c5879 : VerifiedNonhalting4 := ⟨c5879M,
  GhostNGram.check_neverHalts c5879M c5879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5879t_closed)⟩
noncomputable def c5880M : Machine 4 := unpackMachine4 5185879557
noncomputable def c5880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40f100c0cfcf3f30f1
noncomputable def c5880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8003
noncomputable def c5880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5880tl c5880tr
noncomputable def c5880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5880t⟩
theorem c5880tl_closed : every (GhostNGram.checkLocal c5880M c5880S 1) c5880tl.values = true := by
  decide +kernel
theorem c5880tr_closed : every (GhostNGram.checkLocal c5880M c5880S 1) c5880tr.values = true := by
  decide +kernel
theorem c5880t_closed : every (GhostNGram.checkLocal c5880M c5880S 1) c5880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5880tl c5880tr (by decide +kernel) c5880tl_closed c5880tr_closed
noncomputable def c5880 : VerifiedNonhalting4 := ⟨c5880M,
  GhostNGram.check_neverHalts c5880M c5880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5880t_closed)⟩
noncomputable def c5881M : Machine 4 := unpackMachine4 5313879557
noncomputable def c5881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3f00f100c0c3033f30f1
noncomputable def c5881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f003c03cc0f3fcbff200c83f2cfc8003
noncomputable def c5881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5881tl c5881tr
noncomputable def c5881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5881t⟩
theorem c5881tl_closed : every (GhostNGram.checkLocal c5881M c5881S 1) c5881tl.values = true := by
  decide +kernel
theorem c5881tr_closed : every (GhostNGram.checkLocal c5881M c5881S 1) c5881tr.values = true := by
  decide +kernel
theorem c5881t_closed : every (GhostNGram.checkLocal c5881M c5881S 1) c5881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5881tl c5881tr (by decide +kernel) c5881tl_closed c5881tr_closed
noncomputable def c5881 : VerifiedNonhalting4 := ⟨c5881M,
  GhostNGram.check_neverHalts c5881M c5881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5881t_closed)⟩
noncomputable def c5882M : Machine 4 := unpackMachine4 5953879557
noncomputable def c5882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3f00f100c3c3033f30f1
noncomputable def c5882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f033c03fc0f3fcbff230c83f2cfc8033
noncomputable def c5882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5882tl c5882tr
noncomputable def c5882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5882t⟩
theorem c5882tl_closed : every (GhostNGram.checkLocal c5882M c5882S 1) c5882tl.values = true := by
  decide +kernel
theorem c5882tr_closed : every (GhostNGram.checkLocal c5882M c5882S 1) c5882tr.values = true := by
  decide +kernel
theorem c5882t_closed : every (GhostNGram.checkLocal c5882M c5882S 1) c5882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5882tl c5882tr (by decide +kernel) c5882tl_closed c5882tr_closed
noncomputable def c5882 : VerifiedNonhalting4 := ⟨c5882M,
  GhostNGram.check_neverHalts c5882M c5882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5882t_closed)⟩
noncomputable def c5883M : Machine 4 := unpackMachine4 6209879557
noncomputable def c5883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40f100c0cfcf3f30f1
noncomputable def c5883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8033
noncomputable def c5883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5883tl c5883tr
noncomputable def c5883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5883t⟩
theorem c5883tl_closed : every (GhostNGram.checkLocal c5883M c5883S 1) c5883tl.values = true := by
  decide +kernel
theorem c5883tr_closed : every (GhostNGram.checkLocal c5883M c5883S 1) c5883tr.values = true := by
  decide +kernel
theorem c5883t_closed : every (GhostNGram.checkLocal c5883M c5883S 1) c5883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5883tl c5883tr (by decide +kernel) c5883tl_closed c5883tr_closed
noncomputable def c5883 : VerifiedNonhalting4 := ⟨c5883M,
  GhostNGram.check_neverHalts c5883M c5883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5883t_closed)⟩
noncomputable def c5884M : Machine 4 := unpackMachine4 15617879557
noncomputable def c5884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f43fdcff40f100c0cfcf3f30f1
noncomputable def c5884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffff20fcb3f23fc8003
noncomputable def c5884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5884tl c5884tr
noncomputable def c5884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5884t⟩
theorem c5884tl_closed : every (GhostNGram.checkLocal c5884M c5884S 1) c5884tl.values = true := by
  decide +kernel
theorem c5884tr_closed : every (GhostNGram.checkLocal c5884M c5884S 1) c5884tr.values = true := by
  decide +kernel
theorem c5884t_closed : every (GhostNGram.checkLocal c5884M c5884S 1) c5884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5884tl c5884tr (by decide +kernel) c5884tl_closed c5884tr_closed
noncomputable def c5884 : VerifiedNonhalting4 := ⟨c5884M,
  GhostNGram.check_neverHalts c5884M c5884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5884t_closed)⟩
noncomputable def c5885M : Machine 4 := unpackMachine4 15809879557
noncomputable def c5885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff43f2f00cc3d00c0cfc03c7c3d
noncomputable def c5885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5885t⟩
theorem c5885t_closed : every (GhostNGram.checkLocal c5885M c5885S 1) c5885t.values = true := by
  decide +kernel
noncomputable def c5885 : VerifiedNonhalting4 := ⟨c5885M,
  GhostNGram.check_neverHalts c5885M c5885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5885t_closed)⟩
noncomputable def c5886M : Machine 4 := unpackMachine4 16257879557
noncomputable def c5886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cfc3d00c0cfc03c43fd
noncomputable def c5886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5886t⟩
theorem c5886t_closed : every (GhostNGram.checkLocal c5886M c5886S 1) c5886t.values = true := by
  decide +kernel
noncomputable def c5886 : VerifiedNonhalting4 := ⟨c5886M,
  GhostNGram.check_neverHalts c5886M c5886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5886t_closed)⟩
noncomputable def c5887M : Machine 4 := unpackMachine4 16385879557
noncomputable def c5887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff43f2f0cfc3d0ff7cfc00c0cfc03c4ffd
noncomputable def c5887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5887t⟩
theorem c5887t_closed : every (GhostNGram.checkLocal c5887M c5887S 1) c5887t.values = true := by
  decide +kernel
noncomputable def c5887 : VerifiedNonhalting4 := ⟨c5887M,
  GhostNGram.check_neverHalts c5887M c5887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5887t_closed)⟩
noncomputable def c5888M : Machine 4 := unpackMachine4 16577879557
noncomputable def c5888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcbc3333ffc3d00c0cfc03c43fd
noncomputable def c5888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5888t⟩
theorem c5888t_closed : every (GhostNGram.checkLocal c5888M c5888S 1) c5888t.values = true := by
  decide +kernel
noncomputable def c5888 : VerifiedNonhalting4 := ⟨c5888M,
  GhostNGram.check_neverHalts c5888M c5888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5888t_closed)⟩
noncomputable def c5889M : Machine 4 := unpackMachine4 16648279557
noncomputable def c5889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc0ef0ffcf2f0c8cf20fcbcfd03c4cfd33f0030f0c3c3cc0c43fd
noncomputable def c5889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5889t⟩
theorem c5889t_closed : every (GhostNGram.checkLocal c5889M c5889S 1) c5889t.values = true := by
  decide +kernel
noncomputable def c5889 : VerifiedNonhalting4 := ⟨c5889M,
  GhostNGram.check_neverHalts c5889M c5889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5889t_closed)⟩
noncomputable def c5890M : Machine 4 := unpackMachine4 18113879557
noncomputable def c5890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3f00f100c0c3033f30f1
noncomputable def c5890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3fcbff2c0c83f2cfcbc03
noncomputable def c5890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5890tl c5890tr
noncomputable def c5890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5890t⟩
theorem c5890tl_closed : every (GhostNGram.checkLocal c5890M c5890S 1) c5890tl.values = true := by
  decide +kernel
theorem c5890tr_closed : every (GhostNGram.checkLocal c5890M c5890S 1) c5890tr.values = true := by
  decide +kernel
theorem c5890t_closed : every (GhostNGram.checkLocal c5890M c5890S 1) c5890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5890tl c5890tr (by decide +kernel) c5890tl_closed c5890tr_closed
noncomputable def c5890 : VerifiedNonhalting4 := ⟨c5890M,
  GhostNGram.check_neverHalts c5890M c5890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5890t_closed)⟩
noncomputable def c5891M : Machine 4 := unpackMachine4 18305879557
noncomputable def c5891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c3fd0fc8c3f33f40f103f7c3c00c0c3c33f3cfd
noncomputable def c5891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5891t⟩
theorem c5891t_closed : every (GhostNGram.checkLocal c5891M c5891S 1) c5891t.values = true := by
  decide +kernel
noncomputable def c5891 : VerifiedNonhalting4 := ⟨c5891M,
  GhostNGram.check_neverHalts c5891M c5891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5891t_closed)⟩
noncomputable def c5892M : Machine 4 := unpackMachine4 18753879557
noncomputable def c5892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c83f2f0cccfdf3f4cfc00c3c3003c43fd
noncomputable def c5892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5892t⟩
theorem c5892t_closed : every (GhostNGram.checkLocal c5892M c5892S 1) c5892t.values = true := by
  decide +kernel
noncomputable def c5892 : VerifiedNonhalting4 := ⟨c5892M,
  GhostNGram.check_neverHalts c5892M c5892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5892t_closed)⟩
noncomputable def c5893M : Machine 4 := unpackMachine4 18945879557
noncomputable def c5893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc33f0fc3fd3ff7cfc00c0cfc03c7ffd
noncomputable def c5893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5893t⟩
theorem c5893t_closed : every (GhostNGram.checkLocal c5893M c5893S 1) c5893t.values = true := by
  decide +kernel
noncomputable def c5893 : VerifiedNonhalting4 := ⟨c5893M,
  GhostNGram.check_neverHalts c5893M c5893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5893t_closed)⟩
noncomputable def c5894M : Machine 4 := unpackMachine4 25089879557
noncomputable def c5894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff4cfd0ff4ffc00c0cfc03c43f2
noncomputable def c5894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5894t⟩
theorem c5894t_closed : every (GhostNGram.checkLocal c5894M c5894S 1) c5894t.values = true := by
  decide +kernel
noncomputable def c5894 : VerifiedNonhalting4 := ⟨c5894M,
  GhostNGram.check_neverHalts c5894M c5894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5894t_closed)⟩
noncomputable def c5895M : Machine 4 := unpackMachine4 15617919557
noncomputable def c5895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43f20f0cc3d33f4ffc00c0cfc03c43fd
noncomputable def c5895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5895t⟩
theorem c5895t_closed : every (GhostNGram.checkLocal c5895M c5895S 1) c5895t.values = true := by
  decide +kernel
noncomputable def c5895 : VerifiedNonhalting4 := ⟨c5895M,
  GhostNGram.check_neverHalts c5895M c5895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5895t_closed)⟩
noncomputable def c5896M : Machine 4 := unpackMachine4 837119557
noncomputable def c5896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c5896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f383f20fc4ff10ff4cce
noncomputable def c5896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c5896tl c5896tr
noncomputable def c5896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5896t⟩
theorem c5896tl_closed : every (GhostNGram.checkLocal c5896M c5896S 1) c5896tl.values = true := by
  decide +kernel
theorem c5896tr_closed : every (GhostNGram.checkLocal c5896M c5896S 1) c5896tr.values = true := by
  decide +kernel
theorem c5896t_closed : every (GhostNGram.checkLocal c5896M c5896S 1) c5896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c5896tl c5896tr (by decide +kernel) c5896tl_closed c5896tr_closed
noncomputable def c5896 : VerifiedNonhalting4 := ⟨c5896M,
  GhostNGram.check_neverHalts c5896M c5896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5896t_closed)⟩
noncomputable def c5897M : Machine 4 := unpackMachine4 843519557
noncomputable def c5897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ff400fdc03f403fdcc3f000f1000c030300c3f300f1
noncomputable def c5897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30fcbc3f2c003803f2f0ff40032c00cb03f2
noncomputable def c5897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c5897tll c5897tlr
noncomputable def c5897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33cf3bf3ce00fcc33cef033830cecc33b33ce
noncomputable def c5897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c5897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c5897trl c5897trr
noncomputable def c5897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c5897tl c5897tr
noncomputable def c5897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5897t⟩
theorem c5897tll_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897tll.values = true := by
  decide +kernel
theorem c5897tlr_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897tlr.values = true := by
  decide +kernel
theorem c5897tl_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c5897tll c5897tlr (by decide +kernel) c5897tll_closed c5897tlr_closed
theorem c5897trl_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897trl.values = true := by
  decide +kernel
theorem c5897trr_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897trr.values = true := by
  decide +kernel
theorem c5897tr_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c5897trl c5897trr (by decide +kernel) c5897trl_closed c5897trr_closed
theorem c5897t_closed : every (GhostNGram.checkLocal c5897M c5897S 2) c5897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c5897tl c5897tr (by decide +kernel) c5897tl_closed c5897tr_closed
noncomputable def c5897 : VerifiedNonhalting4 := ⟨c5897M,
  GhostNGram.check_neverHalts c5897M c5897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5897t_closed)⟩
noncomputable def c5898M : Machine 4 := unpackMachine4 16257919557
noncomputable def c5898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c5898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5898t⟩
theorem c5898t_closed : every (GhostNGram.checkLocal c5898M c5898S 1) c5898t.values = true := by
  decide +kernel
noncomputable def c5898 : VerifiedNonhalting4 := ⟨c5898M,
  GhostNGram.check_neverHalts c5898M c5898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5898t_closed)⟩
noncomputable def c5899M : Machine 4 := unpackMachine4 1288199577
noncomputable def c5899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc83ce03c403033f00cd
noncomputable def c5899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5899t⟩
theorem c5899t_closed : every (GhostNGram.checkLocal c5899M c5899S 1) c5899t.values = true := by
  decide +kernel
noncomputable def c5899 : VerifiedNonhalting4 := ⟨c5899M,
  GhostNGram.check_neverHalts c5899M c5899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5899t_closed)⟩
noncomputable def c5900M : Machine 4 := unpackMachine4 3848199577
noncomputable def c5900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c83f20f380f100c0c3033f00cd
noncomputable def c5900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5900t⟩
theorem c5900t_closed : every (GhostNGram.checkLocal c5900M c5900S 1) c5900t.values = true := by
  decide +kernel
noncomputable def c5900 : VerifiedNonhalting4 := ⟨c5900M,
  GhostNGram.check_neverHalts c5900M c5900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5900t_closed)⟩
noncomputable def c5901M : Machine 4 := unpackMachine4 7688199577
noncomputable def c5901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc83ce03c403033f00cd
noncomputable def c5901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5901t⟩
theorem c5901t_closed : every (GhostNGram.checkLocal c5901M c5901S 1) c5901t.values = true := by
  decide +kernel
noncomputable def c5901 : VerifiedNonhalting4 := ⟨c5901M,
  GhostNGram.check_neverHalts c5901M c5901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5901t_closed)⟩
noncomputable def c5902M : Machine 4 := unpackMachine4 10248199577
noncomputable def c5902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c83f20f380f100c0c3033f00cd
noncomputable def c5902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5902t⟩
theorem c5902t_closed : every (GhostNGram.checkLocal c5902M c5902S 1) c5902t.values = true := by
  decide +kernel
noncomputable def c5902 : VerifiedNonhalting4 := ⟨c5902M,
  GhostNGram.check_neverHalts c5902M c5902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5902t_closed)⟩
noncomputable def c5903M : Machine 4 := unpackMachine4 14088199577
noncomputable def c5903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f20f380f100c0c3033f00cd
noncomputable def c5903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5903t⟩
theorem c5903t_closed : every (GhostNGram.checkLocal c5903M c5903S 1) c5903t.values = true := by
  decide +kernel
noncomputable def c5903 : VerifiedNonhalting4 := ⟨c5903M,
  GhostNGram.check_neverHalts c5903M c5903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5903t_closed)⟩
noncomputable def c5904M : Machine 4 := unpackMachine4 16648199577
noncomputable def c5904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337cfc00c3c3033f00f1
noncomputable def c5904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcfce00fc3ce0fcb3f23fcb3ce
noncomputable def c5904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5904tl c5904tr
noncomputable def c5904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5904t⟩
theorem c5904tl_closed : every (GhostNGram.checkLocal c5904M c5904S 1) c5904tl.values = true := by
  decide +kernel
theorem c5904tr_closed : every (GhostNGram.checkLocal c5904M c5904S 1) c5904tr.values = true := by
  decide +kernel
theorem c5904t_closed : every (GhostNGram.checkLocal c5904M c5904S 1) c5904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5904tl c5904tr (by decide +kernel) c5904tl_closed c5904tr_closed
noncomputable def c5904 : VerifiedNonhalting4 := ⟨c5904M,
  GhostNGram.check_neverHalts c5904M c5904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5904t_closed)⟩
noncomputable def c5905M : Machine 4 := unpackMachine4 20488199577
noncomputable def c5905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f383cd0fc803f0fc4ffc03c43f000c00f033f00cd
noncomputable def c5905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5905t⟩
theorem c5905t_closed : every (GhostNGram.checkLocal c5905M c5905S 1) c5905t.values = true := by
  decide +kernel
noncomputable def c5905 : VerifiedNonhalting4 := ⟨c5905M,
  GhostNGram.check_neverHalts c5905M c5905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5905t_closed)⟩
noncomputable def c5906M : Machine 4 := unpackMachine4 21768199577
noncomputable def c5906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc83ce03c403033f00cd
noncomputable def c5906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5906t⟩
theorem c5906t_closed : every (GhostNGram.checkLocal c5906M c5906S 1) c5906t.values = true := by
  decide +kernel
noncomputable def c5906 : VerifiedNonhalting4 := ⟨c5906M,
  GhostNGram.check_neverHalts c5906M c5906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5906t_closed)⟩
noncomputable def c5907M : Machine 4 := unpackMachine4 1288279577
noncomputable def c5907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43f20f380f100c303033f0cf1
noncomputable def c5907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5907t⟩
theorem c5907t_closed : every (GhostNGram.checkLocal c5907M c5907S 1) c5907t.values = true := by
  decide +kernel
noncomputable def c5907 : VerifiedNonhalting4 := ⟨c5907M,
  GhostNGram.check_neverHalts c5907M c5907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5907t_closed)⟩
noncomputable def c5908M : Machine 4 := unpackMachine4 3848279577
noncomputable def c5908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f3ce3f38ff20fcb3f20f3b0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c5908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5908t⟩
theorem c5908t_closed : every (GhostNGram.checkLocal c5908M c5908S 1) c5908t.values = true := by
  decide +kernel
noncomputable def c5908 : VerifiedNonhalting4 := ⟨c5908M,
  GhostNGram.check_neverHalts c5908M c5908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5908t_closed)⟩
noncomputable def c5909M : Machine 4 := unpackMachine4 14088279577
noncomputable def c5909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0fc83ce03c40fd00c3c3033f0cfd
noncomputable def c5909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5909t⟩
theorem c5909t_closed : every (GhostNGram.checkLocal c5909M c5909S 1) c5909t.values = true := by
  decide +kernel
noncomputable def c5909 : VerifiedNonhalting4 := ⟨c5909M,
  GhostNGram.check_neverHalts c5909M c5909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5909t_closed)⟩
noncomputable def c5910M : Machine 4 := unpackMachine4 16648279577
noncomputable def c5910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c83f20f380fd33f4cfc00c3c3003c7cfd
noncomputable def c5910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5910t⟩
theorem c5910t_closed : every (GhostNGram.checkLocal c5910M c5910S 1) c5910t.values = true := by
  decide +kernel
noncomputable def c5910 : VerifiedNonhalting4 := ⟨c5910M,
  GhostNGram.check_neverHalts c5910M c5910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5910t_closed)⟩
noncomputable def c5911M : Machine 4 := unpackMachine4 20488279577
noncomputable def c5911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f20f380f100c00fc33f00fd
noncomputable def c5911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5911t⟩
theorem c5911t_closed : every (GhostNGram.checkLocal c5911M c5911S 1) c5911t.values = true := by
  decide +kernel
noncomputable def c5911 : VerifiedNonhalting4 := ⟨c5911M,
  GhostNGram.check_neverHalts c5911M c5911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5911t_closed)⟩
noncomputable def c5912M : Machine 4 := unpackMachine4 21768279577
noncomputable def c5912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc83ce03c403033f00fd
noncomputable def c5912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5912t⟩
theorem c5912t_closed : every (GhostNGram.checkLocal c5912M c5912S 1) c5912t.values = true := by
  decide +kernel
noncomputable def c5912 : VerifiedNonhalting4 := ⟨c5912M,
  GhostNGram.check_neverHalts c5912M c5912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5912t_closed)⟩
noncomputable def c5913M : Machine 4 := unpackMachine4 2571399577
noncomputable def c5913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3800f00380f20fc80ce033403103c4c3c00c0c3033f0032
noncomputable def c5913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5913t⟩
theorem c5913t_closed : every (GhostNGram.checkLocal c5913M c5913S 1) c5913t.values = true := by
  decide +kernel
noncomputable def c5913 : VerifiedNonhalting4 := ⟨c5913M,
  GhostNGram.check_neverHalts c5913M c5913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5913t_closed)⟩
noncomputable def c5914M : Machine 4 := unpackMachine4 15371399577
noncomputable def c5914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3803f0fc800e03380f10334cfc00c0c3030c4032
noncomputable def c5914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5914t⟩
theorem c5914t_closed : every (GhostNGram.checkLocal c5914M c5914S 1) c5914t.values = true := by
  decide +kernel
noncomputable def c5914 : VerifiedNonhalting4 := ⟨c5914M,
  GhostNGram.check_neverHalts c5914M c5914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5914t_closed)⟩
noncomputable def c5915M : Machine 4 := unpackMachine4 843439577
noncomputable def c5915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cb0cd00cbcf2c3c7cfc03c7c3c00c0c3033f00cd
noncomputable def c5915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccfceff3b3330f38ccef3380ce003b00ec33b3ce
noncomputable def c5915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5915tl c5915tr
noncomputable def c5915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5915t⟩
theorem c5915tl_closed : every (GhostNGram.checkLocal c5915M c5915S 1) c5915tl.values = true := by
  decide +kernel
theorem c5915tr_closed : every (GhostNGram.checkLocal c5915M c5915S 1) c5915tr.values = true := by
  decide +kernel
theorem c5915t_closed : every (GhostNGram.checkLocal c5915M c5915S 1) c5915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5915tl c5915tr (by decide +kernel) c5915tl_closed c5915tr_closed
noncomputable def c5915 : VerifiedNonhalting4 := ⟨c5915M,
  GhostNGram.check_neverHalts c5915M c5915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5915t_closed)⟩
noncomputable def c5916M : Machine 4 := unpackMachine4 2571479577
noncomputable def c5916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8cf2c3c40fdc3f7cfcc0c7c3c00c0c3033f00f1
noncomputable def c5916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce303ccce0f3b3cec0380cecfc8ff2003b0ce
noncomputable def c5916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5916tl c5916tr
noncomputable def c5916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5916t⟩
theorem c5916tl_closed : every (GhostNGram.checkLocal c5916M c5916S 1) c5916tl.values = true := by
  decide +kernel
theorem c5916tr_closed : every (GhostNGram.checkLocal c5916M c5916S 1) c5916tr.values = true := by
  decide +kernel
theorem c5916t_closed : every (GhostNGram.checkLocal c5916M c5916S 1) c5916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5916tl c5916tr (by decide +kernel) c5916tl_closed c5916tr_closed
noncomputable def c5916 : VerifiedNonhalting4 := ⟨c5916M,
  GhostNGram.check_neverHalts c5916M c5916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5916t_closed)⟩
noncomputable def c5917M : Machine 4 := unpackMachine4 15371479577
noncomputable def c5917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcb0f103f70fdf3f3c3100c0c3033f00f1
noncomputable def c5917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3cecf38fce033b0ce3fc800ec038cce
noncomputable def c5917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5917tl c5917tr
noncomputable def c5917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5917t⟩
theorem c5917tl_closed : every (GhostNGram.checkLocal c5917M c5917S 1) c5917tl.values = true := by
  decide +kernel
theorem c5917tr_closed : every (GhostNGram.checkLocal c5917M c5917S 1) c5917tr.values = true := by
  decide +kernel
theorem c5917t_closed : every (GhostNGram.checkLocal c5917M c5917S 1) c5917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5917tl c5917tr (by decide +kernel) c5917tl_closed c5917tr_closed
noncomputable def c5917 : VerifiedNonhalting4 := ⟨c5917M,
  GhostNGram.check_neverHalts c5917M c5917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5917t_closed)⟩
noncomputable def c5918M : Machine 4 := unpackMachine4 843519577
noncomputable def c5918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2c3f4032cfc80f1c3c4cfc00c0c30f3f00fd
noncomputable def c5918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcfcce0f3b0cec0380ce333b3ce
noncomputable def c5918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5918tl c5918tr
noncomputable def c5918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5918t⟩
theorem c5918tl_closed : every (GhostNGram.checkLocal c5918M c5918S 1) c5918tl.values = true := by
  decide +kernel
theorem c5918tr_closed : every (GhostNGram.checkLocal c5918M c5918S 1) c5918tr.values = true := by
  decide +kernel
theorem c5918t_closed : every (GhostNGram.checkLocal c5918M c5918S 1) c5918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5918tl c5918tr (by decide +kernel) c5918tl_closed c5918tr_closed
noncomputable def c5918 : VerifiedNonhalting4 := ⟨c5918M,
  GhostNGram.check_neverHalts c5918M c5918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5918t_closed)⟩
noncomputable def c5919M : Machine 4 := unpackMachine4 3918567577
noncomputable def c5919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce000c3f200c0cfc03c400e
noncomputable def c5919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5919t⟩
theorem c5919t_closed : every (GhostNGram.checkLocal c5919M c5919S 1) c5919t.values = true := by
  decide +kernel
noncomputable def c5919 : VerifiedNonhalting4 := ⟨c5919M,
  GhostNGram.check_neverHalts c5919M c5919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5919t_closed)⟩
noncomputable def c5920M : Machine 4 := unpackMachine4 4110567577
noncomputable def c5920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce000c3f200c0cfc03c400e
noncomputable def c5920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5920t⟩
theorem c5920t_closed : every (GhostNGram.checkLocal c5920M c5920S 1) c5920t.values = true := by
  decide +kernel
noncomputable def c5920 : VerifiedNonhalting4 := ⟨c5920M,
  GhostNGram.check_neverHalts c5920M c5920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5920t_closed)⟩
noncomputable def c5921M : Machine 4 := unpackMachine4 4238567577
noncomputable def c5921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce000c3f200c0cfc03c400e
noncomputable def c5921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5921t⟩
theorem c5921t_closed : every (GhostNGram.checkLocal c5921M c5921S 1) c5921t.values = true := by
  decide +kernel
noncomputable def c5921 : VerifiedNonhalting4 := ⟨c5921M,
  GhostNGram.check_neverHalts c5921M c5921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5921t_closed)⟩
noncomputable def c5922M : Machine 4 := unpackMachine4 4430567577
noncomputable def c5922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce000c3f200c0cfc03c400e
noncomputable def c5922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5922t⟩
theorem c5922t_closed : every (GhostNGram.checkLocal c5922M c5922S 1) c5922t.values = true := by
  decide +kernel
noncomputable def c5922 : VerifiedNonhalting4 := ⟨c5922M,
  GhostNGram.check_neverHalts c5922M c5922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5922t_closed)⟩
noncomputable def c5923M : Machine 4 := unpackMachine4 4750567577
noncomputable def c5923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03330cfc330fc800e00c0cfc03c43ce
noncomputable def c5923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5923t⟩
theorem c5923t_closed : every (GhostNGram.checkLocal c5923M c5923S 1) c5923t.values = true := by
  decide +kernel
noncomputable def c5923 : VerifiedNonhalting4 := ⟨c5923M,
  GhostNGram.check_neverHalts c5923M c5923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5923t_closed)⟩
noncomputable def c5924M : Machine 4 := unpackMachine4 4942567577
noncomputable def c5924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce00cc3f200c0cfc03c400e
noncomputable def c5924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5924t⟩
theorem c5924t_closed : every (GhostNGram.checkLocal c5924M c5924S 1) c5924t.values = true := by
  decide +kernel
noncomputable def c5924 : VerifiedNonhalting4 := ⟨c5924M,
  GhostNGram.check_neverHalts c5924M c5924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5924t_closed)⟩
noncomputable def c5925M : Machine 4 := unpackMachine4 5070567577
noncomputable def c5925t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c0033003cc03f300fc8000e000c030fc003c403ce
noncomputable def c5925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c5925t⟩
theorem c5925t_closed : every (GhostNGram.checkLocal c5925M c5925S 2) c5925t.values = true := by
  decide +kernel
noncomputable def c5925 : VerifiedNonhalting4 := ⟨c5925M,
  GhostNGram.check_neverHalts c5925M c5925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5925t_closed)⟩
noncomputable def c5926M : Machine 4 := unpackMachine4 5262567577
noncomputable def c5926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03383ce000c0f103c8cfc00c0c3c00c43f2
noncomputable def c5926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5926t⟩
theorem c5926t_closed : every (GhostNGram.checkLocal c5926M c5926S 1) c5926t.values = true := by
  decide +kernel
noncomputable def c5926 : VerifiedNonhalting4 := ⟨c5926M,
  GhostNGram.check_neverHalts c5926M c5926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5926t_closed)⟩
noncomputable def c5927M : Machine 4 := unpackMachine4 5902567577
noncomputable def c5927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc00f03c43f200c0cfc30c40ce
noncomputable def c5927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5927t⟩
theorem c5927t_closed : every (GhostNGram.checkLocal c5927M c5927S 1) c5927t.values = true := by
  decide +kernel
noncomputable def c5927 : VerifiedNonhalting4 := ⟨c5927M,
  GhostNGram.check_neverHalts c5927M c5927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5927t_closed)⟩
noncomputable def c5928M : Machine 4 := unpackMachine4 16718567577
noncomputable def c5928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ffcf38c0e0f38fcecfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c5928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5928t⟩
theorem c5928t_closed : every (GhostNGram.checkLocal c5928M c5928S 1) c5928t.values = true := by
  decide +kernel
noncomputable def c5928 : VerifiedNonhalting4 := ⟨c5928M,
  GhostNGram.check_neverHalts c5928M c5928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5928t_closed)⟩
noncomputable def c5929M : Machine 4 := unpackMachine4 16910567577
noncomputable def c5929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcfce0f3b3ce000cff20fcb3f203c403033f3cfcc3c4c0e
noncomputable def c5929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5929t⟩
theorem c5929t_closed : every (GhostNGram.checkLocal c5929M c5929S 1) c5929t.values = true := by
  decide +kernel
noncomputable def c5929 : VerifiedNonhalting4 := ⟨c5929M,
  GhostNGram.check_neverHalts c5929M c5929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5929t_closed)⟩
noncomputable def c5930M : Machine 4 := unpackMachine4 17550567577
noncomputable def c5930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c5930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3303fffce0f3b3ce3f3b033
noncomputable def c5930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c5930tl c5930tr
noncomputable def c5930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5930t⟩
theorem c5930tl_closed : every (GhostNGram.checkLocal c5930M c5930S 1) c5930tl.values = true := by
  decide +kernel
theorem c5930tr_closed : every (GhostNGram.checkLocal c5930M c5930S 1) c5930tr.values = true := by
  decide +kernel
theorem c5930t_closed : every (GhostNGram.checkLocal c5930M c5930S 1) c5930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c5930tl c5930tr (by decide +kernel) c5930tl_closed c5930tr_closed
noncomputable def c5930 : VerifiedNonhalting4 := ⟨c5930M,
  GhostNGram.check_neverHalts c5930M c5930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5930t_closed)⟩
noncomputable def c5931M : Machine 4 := unpackMachine4 17742567577
noncomputable def c5931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cccf100c0cfc03c43f2
noncomputable def c5931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5931t⟩
theorem c5931t_closed : every (GhostNGram.checkLocal c5931M c5931S 1) c5931t.values = true := by
  decide +kernel
noncomputable def c5931 : VerifiedNonhalting4 := ⟨c5931M,
  GhostNGram.check_neverHalts c5931M c5931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5931t_closed)⟩
noncomputable def c5932M : Machine 4 := unpackMachine4 18062567577
noncomputable def c5932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcb03103c4cfc00c3c3cf3f30f1
noncomputable def c5932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00f03f30fcfceff383ce333bccecf38c03
noncomputable def c5932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5932tl c5932tr
noncomputable def c5932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5932t⟩
theorem c5932tl_closed : every (GhostNGram.checkLocal c5932M c5932S 1) c5932tl.values = true := by
  decide +kernel
theorem c5932tr_closed : every (GhostNGram.checkLocal c5932M c5932S 1) c5932tr.values = true := by
  decide +kernel
theorem c5932t_closed : every (GhostNGram.checkLocal c5932M c5932S 1) c5932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5932tl c5932tr (by decide +kernel) c5932tl_closed c5932tr_closed
noncomputable def c5932 : VerifiedNonhalting4 := ⟨c5932M,
  GhostNGram.check_neverHalts c5932M c5932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5932t_closed)⟩
noncomputable def c5933M : Machine 4 := unpackMachine4 18702567577
noncomputable def c5933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2f0c40f100c0cfcf3f30f1
noncomputable def c5933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffff38c330f3b3ce3f3bc33
noncomputable def c5933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5933tl c5933tr
noncomputable def c5933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5933t⟩
theorem c5933tl_closed : every (GhostNGram.checkLocal c5933M c5933S 1) c5933tl.values = true := by
  decide +kernel
theorem c5933tr_closed : every (GhostNGram.checkLocal c5933M c5933S 1) c5933tr.values = true := by
  decide +kernel
theorem c5933t_closed : every (GhostNGram.checkLocal c5933M c5933S 1) c5933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5933tl c5933tr (by decide +kernel) c5933tl_closed c5933tr_closed
noncomputable def c5933 : VerifiedNonhalting4 := ⟨c5933M,
  GhostNGram.check_neverHalts c5933M c5933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5933t_closed)⟩
noncomputable def c5934M : Machine 4 := unpackMachine4 859439577
noncomputable def c5934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff0ff0f0f0f3000c0c3033c3f3c
noncomputable def c5934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0ccc30e33383ce33c83f20f340320cc8ff2
noncomputable def c5934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c5934tl c5934tr
noncomputable def c5934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5934t⟩
theorem c5934tl_closed : every (GhostNGram.checkLocal c5934M c5934S 1) c5934tl.values = true := by
  decide +kernel
theorem c5934tr_closed : every (GhostNGram.checkLocal c5934M c5934S 1) c5934tr.values = true := by
  decide +kernel
theorem c5934t_closed : every (GhostNGram.checkLocal c5934M c5934S 1) c5934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c5934tl c5934tr (by decide +kernel) c5934tl_closed c5934tr_closed
noncomputable def c5934 : VerifiedNonhalting4 := ⟨c5934M,
  GhostNGram.check_neverHalts c5934M c5934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5934t_closed)⟩
noncomputable def c5935M : Machine 4 := unpackMachine4 2587479577
noncomputable def c5935tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47326caae0003b5b2ab80472d6caae0003c9b2ab8000ed93aae000381b2ab8000000006010bc8000694000e000da5011c81b2ab8
noncomputable def c5935tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11cb64d6dc8c72d6b5b7011cc9ad6dc8c7326b5b7231c81ad6dc04720035b7231c800d6dc047206b5b7011cb5ad6dc
noncomputable def c5935tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939973320) c5935tlll c5935tllr
noncomputable def c5935tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11400035b5000036d627400049d589d0000d9562750b40000281047206c9b7011cb5b26dc047326c9b700000003281
noncomputable def c5935tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11449adbc98c5006b6f2411435adbc98c50d6b6f26314000dbc90450d6caee411449b2bb904500036f2411401adbc9
noncomputable def c5935tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74089966521) c5935tlrl c5935tlrr
noncomputable def c5935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412889036508) c5935tll c5935tlr
noncomputable def c5935trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22858005ca20000d938e080000db2382000001b647800000653820450d936f26314364dbc90022d95639400049ce382
noncomputable def c5935trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x364e746046326df288008b657ca2045006c9cb8118b5b7ca2002206df28811881b7ca20022d6df288008c9b7ca2
noncomputable def c5935trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2338647202) c5935trll c5935trlr
noncomputable def c5935trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118c9ad9660022d6b6598118b5ad966002326b659800881ad9660022d6c9d1800049b27468a16003659811881ad966
noncomputable def c5935trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118c9b24570022d6c915c118b5b2457002326c915c00881b24578a16000103c008806d4570022d93915c11881b2457
noncomputable def c5935trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2338642278) c5935trrl c5935trrr
noncomputable def c5935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56305478) c5935trl c5935trr
noncomputable def c5935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410627652553) c5935tl c5935tr
noncomputable def c5935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9364d6c80d9364e6c9b26b5ad681ad00da00340018000), (unpackWindows 5 3 5 0x2310023142c1140000), c5935t⟩
theorem c5935tlll_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tlll.values = true := by
  decide +kernel
theorem c5935tllr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tllr.values = true := by
  decide +kernel
theorem c5935tll_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939973320) c5935tlll c5935tllr (by decide +kernel) c5935tlll_closed c5935tllr_closed
theorem c5935tlrl_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tlrl.values = true := by
  decide +kernel
theorem c5935tlrr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tlrr.values = true := by
  decide +kernel
theorem c5935tlr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74089966521) c5935tlrl c5935tlrr (by decide +kernel) c5935tlrl_closed c5935tlrr_closed
theorem c5935tl_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412889036508) c5935tll c5935tlr (by decide +kernel) c5935tll_closed c5935tlr_closed
theorem c5935trll_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trll.values = true := by
  decide +kernel
theorem c5935trlr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trlr.values = true := by
  decide +kernel
theorem c5935trl_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2338647202) c5935trll c5935trlr (by decide +kernel) c5935trll_closed c5935trlr_closed
theorem c5935trrl_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trrl.values = true := by
  decide +kernel
theorem c5935trrr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trrr.values = true := by
  decide +kernel
theorem c5935trr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2338642278) c5935trrl c5935trrr (by decide +kernel) c5935trrl_closed c5935trrr_closed
theorem c5935tr_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56305478) c5935trl c5935trr (by decide +kernel) c5935trl_closed c5935trr_closed
theorem c5935t_closed : every (GhostNGram.checkLocal c5935M c5935S 2) c5935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410627652553) c5935tl c5935tr (by decide +kernel) c5935tl_closed c5935tr_closed
noncomputable def c5935 : VerifiedNonhalting4 := ⟨c5935M,
  GhostNGram.check_neverHalts c5935M c5935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5935t_closed)⟩
noncomputable def c5936M : Machine 4 := unpackMachine4 15387479577
noncomputable def c5936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04003806dac84ad20000a04003baf8ab8000000006000038003694000f8762ae0003def8ab8
noncomputable def c5936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e08114baf7be104537bdef84114970ebe10000ec562740005f1589d0452000d6d4114e1d7be1
noncomputable def c5936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14375069) c5936tll c5936tlr
noncomputable def c5936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x237bdf098008e1d7c260022ebdf09a2958005c2600017c38e080000db2382000001b6478008970ec26
noncomputable def c5936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x237be135c008e1d84d70022ebe135e295800048f00018761d180003af874600017be1d18008806d4d7
noncomputable def c5936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74223159086) c5936trl c5936trr
noncomputable def c5936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61924226) c5936tl c5936tr
noncomputable def c5936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdf0ebe30ec00b8bdeeebdf0eb970e00da00140018000), (unpackWindows 4 3 5 0x2314ac1148000), c5936t⟩
theorem c5936tll_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936tll.values = true := by
  decide +kernel
theorem c5936tlr_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936tlr.values = true := by
  decide +kernel
theorem c5936tl_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14375069) c5936tll c5936tlr (by decide +kernel) c5936tll_closed c5936tlr_closed
theorem c5936trl_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936trl.values = true := by
  decide +kernel
theorem c5936trr_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936trr.values = true := by
  decide +kernel
theorem c5936tr_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74223159086) c5936trl c5936trr (by decide +kernel) c5936trl_closed c5936trr_closed
theorem c5936t_closed : every (GhostNGram.checkLocal c5936M c5936S 2) c5936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61924226) c5936tl c5936tr (by decide +kernel) c5936tl_closed c5936tr_closed
noncomputable def c5936 : VerifiedNonhalting4 := ⟨c5936M,
  GhostNGram.check_neverHalts c5936M c5936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5936t_closed)⟩
noncomputable def c5937M : Machine 4 := unpackMachine4 222567577
noncomputable def c5937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3f203383ce3ff00f100c0c3c33f00f2
noncomputable def c5937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5937t⟩
theorem c5937t_closed : every (GhostNGram.checkLocal c5937M c5937S 1) c5937t.values = true := by
  decide +kernel
noncomputable def c5937 : VerifiedNonhalting4 := ⟨c5937M,
  GhostNGram.check_neverHalts c5937M c5937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5937t_closed)⟩
noncomputable def c5938M : Machine 4 := unpackMachine4 4126567577
noncomputable def c5938t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000303c0c03c300fc8000e000c030fc003c403ce
noncomputable def c5938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c5938t⟩
theorem c5938t_closed : every (GhostNGram.checkLocal c5938M c5938S 2) c5938t.values = true := by
  decide +kernel
noncomputable def c5938 : VerifiedNonhalting4 := ⟨c5938M,
  GhostNGram.check_neverHalts c5938M c5938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5938t_closed)⟩
noncomputable def c5939M : Machine 4 := unpackMachine4 2142567577
noncomputable def c5939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c00f00fc0cfc
noncomputable def c5939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfce0ccccce33c83f23fc83ce
noncomputable def c5939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5939tl c5939tr
noncomputable def c5939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5939t⟩
theorem c5939tl_closed : every (GhostNGram.checkLocal c5939M c5939S 1) c5939tl.values = true := by
  decide +kernel
theorem c5939tr_closed : every (GhostNGram.checkLocal c5939M c5939S 1) c5939tr.values = true := by
  decide +kernel
theorem c5939t_closed : every (GhostNGram.checkLocal c5939M c5939S 1) c5939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5939tl c5939tr (by decide +kernel) c5939tl_closed c5939tr_closed
noncomputable def c5939 : VerifiedNonhalting4 := ⟨c5939M,
  GhostNGram.check_neverHalts c5939M c5939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5939t_closed)⟩
noncomputable def c5940M : Machine 4 := unpackMachine4 3422567577
noncomputable def c5940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce0ccccce0fc8ff20f383f1fff00f1f3f0030f0f0cfc3ff0cf2
noncomputable def c5940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5940t⟩
theorem c5940t_closed : every (GhostNGram.checkLocal c5940M c5940S 1) c5940t.values = true := by
  decide +kernel
noncomputable def c5940 : VerifiedNonhalting4 := ⟨c5940M,
  GhostNGram.check_neverHalts c5940M c5940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5940t_closed)⟩
noncomputable def c5941M : Machine 4 := unpackMachine4 4702567577
noncomputable def c5941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff3ffc03c4cfc00c0c3cf0f3cfc
noncomputable def c5941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfce0ccccce0fc8ff203383ce
noncomputable def c5941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5941tl c5941tr
noncomputable def c5941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5941t⟩
theorem c5941tl_closed : every (GhostNGram.checkLocal c5941M c5941S 1) c5941tl.values = true := by
  decide +kernel
theorem c5941tr_closed : every (GhostNGram.checkLocal c5941M c5941S 1) c5941tr.values = true := by
  decide +kernel
theorem c5941t_closed : every (GhostNGram.checkLocal c5941M c5941S 1) c5941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5941tl c5941tr (by decide +kernel) c5941tl_closed c5941tr_closed
noncomputable def c5941 : VerifiedNonhalting4 := ⟨c5941M,
  GhostNGram.check_neverHalts c5941M c5941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5941t_closed)⟩
noncomputable def c5942M : Machine 4 := unpackMachine4 8542567577
noncomputable def c5942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce0ccccce0fc8ff20f380f13ff3ffc33f0030f0f3f3cf3f0cf2
noncomputable def c5942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5942t⟩
theorem c5942t_closed : every (GhostNGram.checkLocal c5942M c5942S 1) c5942t.values = true := by
  decide +kernel
noncomputable def c5942 : VerifiedNonhalting4 := ⟨c5942M,
  GhostNGram.check_neverHalts c5942M c5942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5942t_closed)⟩
noncomputable def c5943M : Machine 4 := unpackMachine4 9822567577
noncomputable def c5943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cfc3ff3ffc3cf3f3c00c0c3cf0f0cfc
noncomputable def c5943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3ce3f383333fc80ce03c8cf20fc8cce
noncomputable def c5943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5943tl c5943tr
noncomputable def c5943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5943t⟩
theorem c5943tl_closed : every (GhostNGram.checkLocal c5943M c5943S 1) c5943tl.values = true := by
  decide +kernel
theorem c5943tr_closed : every (GhostNGram.checkLocal c5943M c5943S 1) c5943tr.values = true := by
  decide +kernel
theorem c5943t_closed : every (GhostNGram.checkLocal c5943M c5943S 1) c5943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5943tl c5943tr (by decide +kernel) c5943tl_closed c5943tr_closed
noncomputable def c5943 : VerifiedNonhalting4 := ⟨c5943M,
  GhostNGram.check_neverHalts c5943M c5943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5943t_closed)⟩
noncomputable def c5944M : Machine 4 := unpackMachine4 16222567577
noncomputable def c5944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c7cfc00c3c3c33f0ffc
noncomputable def c5944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce0ccccce33c83f23fc83ce
noncomputable def c5944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5944tl c5944tr
noncomputable def c5944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5944t⟩
theorem c5944tl_closed : every (GhostNGram.checkLocal c5944M c5944S 1) c5944tl.values = true := by
  decide +kernel
theorem c5944tr_closed : every (GhostNGram.checkLocal c5944M c5944S 1) c5944tr.values = true := by
  decide +kernel
theorem c5944t_closed : every (GhostNGram.checkLocal c5944M c5944S 1) c5944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5944tl c5944tr (by decide +kernel) c5944tl_closed c5944tr_closed
noncomputable def c5944 : VerifiedNonhalting4 := ⟨c5944M,
  GhostNGram.check_neverHalts c5944M c5944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5944t_closed)⟩
noncomputable def c5945M : Machine 4 := unpackMachine4 17502567577
noncomputable def c5945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f3833333383f23fc83ce03c4ffcfff0cfc00c3c3cf3f0cf2
noncomputable def c5945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5945t⟩
theorem c5945t_closed : every (GhostNGram.checkLocal c5945M c5945S 1) c5945t.values = true := by
  decide +kernel
noncomputable def c5945 : VerifiedNonhalting4 := ⟨c5945M,
  GhostNGram.check_neverHalts c5945M c5945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5945t_closed)⟩
noncomputable def c5946M : Machine 4 := unpackMachine4 21342567577
noncomputable def c5946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3f3c00c00f0f0f0cfc
noncomputable def c5946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce0ccccce33c83f23fc83ce
noncomputable def c5946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5946tl c5946tr
noncomputable def c5946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5946t⟩
theorem c5946tl_closed : every (GhostNGram.checkLocal c5946M c5946S 1) c5946tl.values = true := by
  decide +kernel
theorem c5946tr_closed : every (GhostNGram.checkLocal c5946M c5946S 1) c5946tr.values = true := by
  decide +kernel
theorem c5946t_closed : every (GhostNGram.checkLocal c5946M c5946S 1) c5946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5946tl c5946tr (by decide +kernel) c5946tl_closed c5946tr_closed
noncomputable def c5946 : VerifiedNonhalting4 := ⟨c5946M,
  GhostNGram.check_neverHalts c5946M c5946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5946t_closed)⟩
noncomputable def c5947M : Machine 4 := unpackMachine4 22622567577
noncomputable def c5947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfce0ccccce0fc8ff20f380f13ff3ffc33f0030f0f3f3cf3f0cf2
noncomputable def c5947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5947t⟩
theorem c5947t_closed : every (GhostNGram.checkLocal c5947M c5947S 1) c5947t.values = true := by
  decide +kernel
noncomputable def c5947 : VerifiedNonhalting4 := ⟨c5947M,
  GhostNGram.check_neverHalts c5947M c5947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5947t_closed)⟩
noncomputable def c5948M : Machine 4 := unpackMachine4 23902567577
noncomputable def c5948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc3cf3f3c00c0c3cf0f0cfc
noncomputable def c5948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f38fce0ccc0ce33c83f23fc8cce
noncomputable def c5948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5948tl c5948tr
noncomputable def c5948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5948t⟩
theorem c5948tl_closed : every (GhostNGram.checkLocal c5948M c5948S 1) c5948tl.values = true := by
  decide +kernel
theorem c5948tr_closed : every (GhostNGram.checkLocal c5948M c5948S 1) c5948tr.values = true := by
  decide +kernel
theorem c5948t_closed : every (GhostNGram.checkLocal c5948M c5948S 1) c5948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5948tl c5948tr (by decide +kernel) c5948tl_closed c5948tr_closed
noncomputable def c5948 : VerifiedNonhalting4 := ⟨c5948M,
  GhostNGram.check_neverHalts c5948M c5948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5948t_closed)⟩
noncomputable def c5949M : Machine 4 := unpackMachine4 25182567577
noncomputable def c5949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc03c4cf233f3cfc00c3c3cfcf0ffc
noncomputable def c5949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f300fc3ce3038f0e3338fce
noncomputable def c5949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5949tl c5949tr
noncomputable def c5949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5949t⟩
theorem c5949tl_closed : every (GhostNGram.checkLocal c5949M c5949S 1) c5949tl.values = true := by
  decide +kernel
theorem c5949tr_closed : every (GhostNGram.checkLocal c5949M c5949S 1) c5949tr.values = true := by
  decide +kernel
theorem c5949t_closed : every (GhostNGram.checkLocal c5949M c5949S 1) c5949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5949tl c5949tr (by decide +kernel) c5949tl_closed c5949tr_closed
noncomputable def c5949 : VerifiedNonhalting4 := ⟨c5949M,
  GhostNGram.check_neverHalts c5949M c5949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5949t_closed)⟩
noncomputable def c5950M : Machine 4 := unpackMachine4 4766567577
noncomputable def c5950t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c33cf033fc0cc0f3300fcbc00e000c030fc003c403ce
noncomputable def c5950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5950t⟩
theorem c5950t_closed : every (GhostNGram.checkLocal c5950M c5950S 2) c5950t.values = true := by
  decide +kernel
noncomputable def c5950 : VerifiedNonhalting4 := ⟨c5950M,
  GhostNGram.check_neverHalts c5950M c5950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5950t_closed)⟩
noncomputable def c5951M : Machine 4 := unpackMachine4 8606567577
noncomputable def c5951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0ce03c43f233f003030f0f3c3ff03ce
noncomputable def c5951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5951t⟩
theorem c5951t_closed : every (GhostNGram.checkLocal c5951M c5951S 1) c5951t.values = true := by
  decide +kernel
noncomputable def c5951 : VerifiedNonhalting4 := ⟨c5951M,
  GhostNGram.check_neverHalts c5951M c5951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5951t_closed)⟩
noncomputable def c5952M : Machine 4 := unpackMachine4 21406567577
noncomputable def c5952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3f20f38ffc00c0cfc03c4333
noncomputable def c5952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5952t⟩
theorem c5952t_closed : every (GhostNGram.checkLocal c5952M c5952S 1) c5952t.values = true := by
  decide +kernel
noncomputable def c5952 : VerifiedNonhalting4 := ⟨c5952M,
  GhostNGram.check_neverHalts c5952M c5952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5952t_closed)⟩
noncomputable def c5953M : Machine 4 := unpackMachine4 1320199577
noncomputable def c5953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefff83fe3fcbff2cff83f23337ccd03c403033f3cfcc3c73f2
noncomputable def c5953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5953t⟩
theorem c5953t_closed : every (GhostNGram.checkLocal c5953M c5953S 1) c5953t.values = true := by
  decide +kernel
noncomputable def c5953 : VerifiedNonhalting4 := ⟨c5953M,
  GhostNGram.check_neverHalts c5953M c5953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5953t_closed)⟩
noncomputable def c5954M : Machine 4 := unpackMachine4 3880199577
noncomputable def c5954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf3f00f100c0c3033f30f1
noncomputable def c5954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cffefff800fffc83fe0fcb3f23fcb3fe
noncomputable def c5954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5954tl c5954tr
noncomputable def c5954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5954t⟩
theorem c5954tl_closed : every (GhostNGram.checkLocal c5954M c5954S 1) c5954tl.values = true := by
  decide +kernel
theorem c5954tr_closed : every (GhostNGram.checkLocal c5954M c5954S 1) c5954tr.values = true := by
  decide +kernel
theorem c5954t_closed : every (GhostNGram.checkLocal c5954M c5954S 1) c5954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5954tl c5954tr (by decide +kernel) c5954tl_closed c5954tr_closed
noncomputable def c5954 : VerifiedNonhalting4 := ⟨c5954M,
  GhostNGram.check_neverHalts c5954M c5954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5954t_closed)⟩
noncomputable def c5955M : Machine 4 := unpackMachine4 7720199577
noncomputable def c5955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f20ff800f03c40cd00c0c3033f0ccd
noncomputable def c5955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5955t⟩
theorem c5955t_closed : every (GhostNGram.checkLocal c5955M c5955S 1) c5955t.values = true := by
  decide +kernel
noncomputable def c5955 : VerifiedNonhalting4 := ⟨c5955M,
  GhostNGram.check_neverHalts c5955M c5955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5955t_closed)⟩
noncomputable def c5956M : Machine 4 := unpackMachine4 10280199577
noncomputable def c5956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f20ff80f100c3c3033f0ccd
noncomputable def c5956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5956t⟩
theorem c5956t_closed : every (GhostNGram.checkLocal c5956M c5956S 1) c5956t.values = true := by
  decide +kernel
noncomputable def c5956 : VerifiedNonhalting4 := ⟨c5956M,
  GhostNGram.check_neverHalts c5956M c5956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5956t_closed)⟩
noncomputable def c5957M : Machine 4 := unpackMachine4 14120199577
noncomputable def c5957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf3f00f100c0c3033f30f1
noncomputable def c5957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ffbffe00fc3fecfc8ff2ffcb3fe
noncomputable def c5957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5957tl c5957tr
noncomputable def c5957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5957t⟩
theorem c5957tl_closed : every (GhostNGram.checkLocal c5957M c5957S 1) c5957tl.values = true := by
  decide +kernel
theorem c5957tr_closed : every (GhostNGram.checkLocal c5957M c5957S 1) c5957tr.values = true := by
  decide +kernel
theorem c5957t_closed : every (GhostNGram.checkLocal c5957M c5957S 1) c5957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5957tl c5957tr (by decide +kernel) c5957tl_closed c5957tr_closed
noncomputable def c5957 : VerifiedNonhalting4 := ⟨c5957M,
  GhostNGram.check_neverHalts c5957M c5957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5957t_closed)⟩
noncomputable def c5958M : Machine 4 := unpackMachine4 16680199577
noncomputable def c5958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337cfc00c3c3033f00f1
noncomputable def c5958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fecfc8ff2ffcb3fe
noncomputable def c5958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5958tl c5958tr
noncomputable def c5958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5958t⟩
theorem c5958tl_closed : every (GhostNGram.checkLocal c5958M c5958S 1) c5958tl.values = true := by
  decide +kernel
theorem c5958tr_closed : every (GhostNGram.checkLocal c5958M c5958S 1) c5958tr.values = true := by
  decide +kernel
theorem c5958t_closed : every (GhostNGram.checkLocal c5958M c5958S 1) c5958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5958tl c5958tr (by decide +kernel) c5958tl_closed c5958tr_closed
noncomputable def c5958 : VerifiedNonhalting4 := ⟨c5958M,
  GhostNGram.check_neverHalts c5958M c5958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5958t_closed)⟩
noncomputable def c5959M : Machine 4 := unpackMachine4 20520199577
noncomputable def c5959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c5959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f343f20ff80ff
noncomputable def c5959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5959tl c5959tr
noncomputable def c5959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5959t⟩
theorem c5959tl_closed : every (GhostNGram.checkLocal c5959M c5959S 1) c5959tl.values = true := by
  decide +kernel
theorem c5959tr_closed : every (GhostNGram.checkLocal c5959M c5959S 1) c5959tr.values = true := by
  decide +kernel
theorem c5959t_closed : every (GhostNGram.checkLocal c5959M c5959S 1) c5959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5959tl c5959tr (by decide +kernel) c5959tl_closed c5959tr_closed
noncomputable def c5959 : VerifiedNonhalting4 := ⟨c5959M,
  GhostNGram.check_neverHalts c5959M c5959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5959t_closed)⟩
noncomputable def c5960M : Machine 4 := unpackMachine4 21800199577
noncomputable def c5960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0cfc03c4ccd
noncomputable def c5960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5960t⟩
theorem c5960t_closed : every (GhostNGram.checkLocal c5960M c5960S 1) c5960t.values = true := by
  decide +kernel
noncomputable def c5960 : VerifiedNonhalting4 := ⟨c5960M,
  GhostNGram.check_neverHalts c5960M c5960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5960t_closed)⟩
noncomputable def c5961M : Machine 4 := unpackMachine4 16680239577
noncomputable def c5961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf337c3233f00f100c3c30f0f3c0d
noncomputable def c5961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3fe0fc8cfef3f8c3f
noncomputable def c5961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5961tl c5961tr
noncomputable def c5961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5961t⟩
theorem c5961tl_closed : every (GhostNGram.checkLocal c5961M c5961S 1) c5961tl.values = true := by
  decide +kernel
theorem c5961tr_closed : every (GhostNGram.checkLocal c5961M c5961S 1) c5961tr.values = true := by
  decide +kernel
theorem c5961t_closed : every (GhostNGram.checkLocal c5961M c5961S 1) c5961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5961tl c5961tr (by decide +kernel) c5961tl_closed c5961tr_closed
noncomputable def c5961 : VerifiedNonhalting4 := ⟨c5961M,
  GhostNGram.check_neverHalts c5961M c5961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5961t_closed)⟩
noncomputable def c5962M : Machine 4 := unpackMachine4 1320279577
noncomputable def c5962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fef3f43f23ff8cf1f3c4cfc00c303003c4cfd
noncomputable def c5962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5962t⟩
theorem c5962t_closed : every (GhostNGram.checkLocal c5962M c5962S 1) c5962t.values = true := by
  decide +kernel
noncomputable def c5962 : VerifiedNonhalting4 := ⟨c5962M,
  GhostNGram.check_neverHalts c5962M c5962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5962t_closed)⟩
noncomputable def c5963M : Machine 4 := unpackMachine4 3880279577
noncomputable def c5963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3f00f100c0c3033f30f1
noncomputable def c5963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefff8c0fffc83fe0fcb3f23fcb3fe
noncomputable def c5963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5963tl c5963tr
noncomputable def c5963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5963t⟩
theorem c5963tl_closed : every (GhostNGram.checkLocal c5963M c5963S 1) c5963tl.values = true := by
  decide +kernel
theorem c5963tr_closed : every (GhostNGram.checkLocal c5963M c5963S 1) c5963tr.values = true := by
  decide +kernel
theorem c5963t_closed : every (GhostNGram.checkLocal c5963M c5963S 1) c5963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5963tl c5963tr (by decide +kernel) c5963tl_closed c5963tr_closed
noncomputable def c5963 : VerifiedNonhalting4 := ⟨c5963M,
  GhostNGram.check_neverHalts c5963M c5963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5963t_closed)⟩
noncomputable def c5964M : Machine 4 := unpackMachine4 14120279577
noncomputable def c5964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f20ff80f100c3c3033f0cfd
noncomputable def c5964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5964t⟩
theorem c5964t_closed : every (GhostNGram.checkLocal c5964M c5964S 1) c5964t.values = true := by
  decide +kernel
noncomputable def c5964 : VerifiedNonhalting4 := ⟨c5964M,
  GhostNGram.check_neverHalts c5964M c5964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5964t_closed)⟩
noncomputable def c5965M : Machine 4 := unpackMachine4 16680279577
noncomputable def c5965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fc83fe03c4cfd00c3c3033f3cfd
noncomputable def c5965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5965t⟩
theorem c5965t_closed : every (GhostNGram.checkLocal c5965M c5965S 1) c5965t.values = true := by
  decide +kernel
noncomputable def c5965 : VerifiedNonhalting4 := ⟨c5965M,
  GhostNGram.check_neverHalts c5965M c5965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5965t_closed)⟩
noncomputable def c5966M : Machine 4 := unpackMachine4 20520279577
noncomputable def c5966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c5966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5966t⟩
theorem c5966t_closed : every (GhostNGram.checkLocal c5966M c5966S 1) c5966t.values = true := by
  decide +kernel
noncomputable def c5966 : VerifiedNonhalting4 := ⟨c5966M,
  GhostNGram.check_neverHalts c5966M c5966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5966t_closed)⟩
noncomputable def c5967M : Machine 4 := unpackMachine4 21800279577
noncomputable def c5967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c5967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5967t⟩
theorem c5967t_closed : every (GhostNGram.checkLocal c5967M c5967S 1) c5967t.values = true := by
  decide +kernel
noncomputable def c5967 : VerifiedNonhalting4 := ⟨c5967M,
  GhostNGram.check_neverHalts c5967M c5967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5967t_closed)⟩
noncomputable def c5968M : Machine 4 := unpackMachine4 2603399577
noncomputable def c5968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2f0c8ccdf3340f203c7cfc00c4c3c00c3c3033f30f1
noncomputable def c5968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec03f3fef3f83fe3ff80fec3f8c3e3fcbff2f0f8cfe
noncomputable def c5968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5968tl c5968tr
noncomputable def c5968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5968t⟩
theorem c5968tl_closed : every (GhostNGram.checkLocal c5968M c5968S 1) c5968tl.values = true := by
  decide +kernel
theorem c5968tr_closed : every (GhostNGram.checkLocal c5968M c5968S 1) c5968tr.values = true := by
  decide +kernel
theorem c5968t_closed : every (GhostNGram.checkLocal c5968M c5968S 1) c5968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5968tl c5968tr (by decide +kernel) c5968tl_closed c5968tr_closed
noncomputable def c5968 : VerifiedNonhalting4 := ⟨c5968M,
  GhostNGram.check_neverHalts c5968M c5968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5968t_closed)⟩
noncomputable def c5969M : Machine 4 := unpackMachine4 15403399577
noncomputable def c5969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f23337ccdf0c8c3103c4cfc00c3c30f3f30f1
noncomputable def c5969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03f0ffb3fe3ffb0fe33fbc3effc8c3e03fbcfe
noncomputable def c5969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5969tl c5969tr
noncomputable def c5969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5969t⟩
theorem c5969tl_closed : every (GhostNGram.checkLocal c5969M c5969S 1) c5969tl.values = true := by
  decide +kernel
theorem c5969tr_closed : every (GhostNGram.checkLocal c5969M c5969S 1) c5969tr.values = true := by
  decide +kernel
theorem c5969t_closed : every (GhostNGram.checkLocal c5969M c5969S 1) c5969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5969tl c5969tr (by decide +kernel) c5969tl_closed c5969tr_closed
noncomputable def c5969 : VerifiedNonhalting4 := ⟨c5969M,
  GhostNGram.check_neverHalts c5969M c5969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5969t_closed)⟩
noncomputable def c5970M : Machine 4 := unpackMachine4 1323439577
noncomputable def c5970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff13ff00f10fc43f0cfc00f000c3c30c3c0cfc
noncomputable def c5970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ccfef3f83f2f337c32f0f83fe
noncomputable def c5970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5970tl c5970tr
noncomputable def c5970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5970t⟩
theorem c5970tl_closed : every (GhostNGram.checkLocal c5970M c5970S 1) c5970tl.values = true := by
  decide +kernel
theorem c5970tr_closed : every (GhostNGram.checkLocal c5970M c5970S 1) c5970tr.values = true := by
  decide +kernel
theorem c5970t_closed : every (GhostNGram.checkLocal c5970M c5970S 1) c5970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5970tl c5970tr (by decide +kernel) c5970tl_closed c5970tr_closed
noncomputable def c5970 : VerifiedNonhalting4 := ⟨c5970M,
  GhostNGram.check_neverHalts c5970M c5970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5970t_closed)⟩
noncomputable def c5971M : Machine 4 := unpackMachine4 2603439577
noncomputable def c5971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf337c32f3f00f100c3c3033f30f1
noncomputable def c5971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fffe0c3cf0ff3f83feffcbc3e33f8ffe
noncomputable def c5971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5971tl c5971tr
noncomputable def c5971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5971t⟩
theorem c5971tl_closed : every (GhostNGram.checkLocal c5971M c5971S 1) c5971tl.values = true := by
  decide +kernel
theorem c5971tr_closed : every (GhostNGram.checkLocal c5971M c5971S 1) c5971tr.values = true := by
  decide +kernel
theorem c5971t_closed : every (GhostNGram.checkLocal c5971M c5971S 1) c5971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5971tl c5971tr (by decide +kernel) c5971tl_closed c5971tr_closed
noncomputable def c5971 : VerifiedNonhalting4 := ⟨c5971M,
  GhostNGram.check_neverHalts c5971M c5971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5971t_closed)⟩
noncomputable def c5972M : Machine 4 := unpackMachine4 3883439577
noncomputable def c5972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203cbccdf0cb0f2c3c7cfc03c4c3c00c3c3033f0ccd
noncomputable def c5972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cffefffb30f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c5972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5972tl c5972tr
noncomputable def c5972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5972t⟩
theorem c5972tl_closed : every (GhostNGram.checkLocal c5972M c5972S 1) c5972tl.values = true := by
  decide +kernel
theorem c5972tr_closed : every (GhostNGram.checkLocal c5972M c5972S 1) c5972tr.values = true := by
  decide +kernel
theorem c5972t_closed : every (GhostNGram.checkLocal c5972M c5972S 1) c5972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5972tl c5972tr (by decide +kernel) c5972tl_closed c5972tr_closed
noncomputable def c5972 : VerifiedNonhalting4 := ⟨c5972M,
  GhostNGram.check_neverHalts c5972M c5972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5972t_closed)⟩
noncomputable def c5973M : Machine 4 := unpackMachine4 7723439577
noncomputable def c5973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37ffc33f3cfc3ff00f1
noncomputable def c5973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5973tll c5973tlr
noncomputable def c5973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f2fcc80f2f3cbff2
noncomputable def c5973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffe33fbcfe0ffbffe
noncomputable def c5973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5973trl c5973trr
noncomputable def c5973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5973tl c5973tr
noncomputable def c5973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5973t⟩
theorem c5973tll_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973tll.values = true := by
  decide +kernel
theorem c5973tlr_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973tlr.values = true := by
  decide +kernel
theorem c5973tl_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5973tll c5973tlr (by decide +kernel) c5973tll_closed c5973tlr_closed
theorem c5973trl_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973trl.values = true := by
  decide +kernel
theorem c5973trr_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973trr.values = true := by
  decide +kernel
theorem c5973tr_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5973trl c5973trr (by decide +kernel) c5973trl_closed c5973trr_closed
theorem c5973t_closed : every (GhostNGram.checkLocal c5973M c5973S 1) c5973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5973tl c5973tr (by decide +kernel) c5973tl_closed c5973tr_closed
noncomputable def c5973 : VerifiedNonhalting4 := ⟨c5973M,
  GhostNGram.check_neverHalts c5973M c5973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5973t_closed)⟩
noncomputable def c5974M : Machine 4 := unpackMachine4 15403439577
noncomputable def c5974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c3033f0cf1
noncomputable def c5974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fef0f8cfef3f8ffe
noncomputable def c5974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5974tl c5974tr
noncomputable def c5974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5974t⟩
theorem c5974tl_closed : every (GhostNGram.checkLocal c5974M c5974S 1) c5974tl.values = true := by
  decide +kernel
theorem c5974tr_closed : every (GhostNGram.checkLocal c5974M c5974S 1) c5974tr.values = true := by
  decide +kernel
theorem c5974t_closed : every (GhostNGram.checkLocal c5974M c5974S 1) c5974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5974tl c5974tr (by decide +kernel) c5974tl_closed c5974tr_closed
noncomputable def c5974 : VerifiedNonhalting4 := ⟨c5974M,
  GhostNGram.check_neverHalts c5974M c5974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5974t_closed)⟩
noncomputable def c5975M : Machine 4 := unpackMachine4 16683439577
noncomputable def c5975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c8cfc00c3c30f0f00f1
noncomputable def c5975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfe0fcbc3e33f83fe
noncomputable def c5975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5975tl c5975tr
noncomputable def c5975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5975t⟩
theorem c5975tl_closed : every (GhostNGram.checkLocal c5975M c5975S 1) c5975tl.values = true := by
  decide +kernel
theorem c5975tr_closed : every (GhostNGram.checkLocal c5975M c5975S 1) c5975tr.values = true := by
  decide +kernel
theorem c5975t_closed : every (GhostNGram.checkLocal c5975M c5975S 1) c5975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5975tl c5975tr (by decide +kernel) c5975tl_closed c5975tr_closed
noncomputable def c5975 : VerifiedNonhalting4 := ⟨c5975M,
  GhostNGram.check_neverHalts c5975M c5975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5975t_closed)⟩
noncomputable def c5976M : Machine 4 := unpackMachine4 20523439577
noncomputable def c5976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c5976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337ffc33f3cfc3ff00f1
noncomputable def c5976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c5976tll c5976tlr
noncomputable def c5976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffef3f83fefffbf3effcbc3ef3cbfcdf0cbf320fc8cfe
noncomputable def c5976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5976tl c5976tr
noncomputable def c5976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5976t⟩
theorem c5976tll_closed : every (GhostNGram.checkLocal c5976M c5976S 1) c5976tll.values = true := by
  decide +kernel
theorem c5976tlr_closed : every (GhostNGram.checkLocal c5976M c5976S 1) c5976tlr.values = true := by
  decide +kernel
theorem c5976tl_closed : every (GhostNGram.checkLocal c5976M c5976S 1) c5976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c5976tll c5976tlr (by decide +kernel) c5976tll_closed c5976tlr_closed
theorem c5976tr_closed : every (GhostNGram.checkLocal c5976M c5976S 1) c5976tr.values = true := by
  decide +kernel
theorem c5976t_closed : every (GhostNGram.checkLocal c5976M c5976S 1) c5976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5976tl c5976tr (by decide +kernel) c5976tl_closed c5976tr_closed
noncomputable def c5976 : VerifiedNonhalting4 := ⟨c5976M,
  GhostNGram.check_neverHalts c5976M c5976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5976t_closed)⟩
noncomputable def c5977M : Machine 4 := unpackMachine4 21803439577
noncomputable def c5977tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xed5b100072de4ab7b100072de400007966d979400007b66d97946d5b100072de46d5b10000048ced5b10000048c0000000000180ab567000001806d5a7000001800000700003794
noncomputable def c5977tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xab6ad0000391d00000966d928100000b66d9281055ab0000391ded5b1cdb36de4ab7b1cdb36de4ed5b11cb36de4ab7b11cb36de46d5b1cdb36de40000000003281
noncomputable def c5977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1923806527712740) c5977tlll c5977tllr
noncomputable def c5977tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x55ab00000382ab6adb66d9b556f6adb66d9b55055bdb66d9b55ab6ad966d9b556f6ad966d9b5500015b66d9b35ab6ad00e59b556f6ad00e59b55055bd966d9b55
noncomputable def c5977tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15b66d96beed5b5000006a600015000036be00015966d96be000000006fa9e00000cdb2fa9e000000006538200000cdb25382002ad0000058e6d5b5000006a6
noncomputable def c5977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3015603912704898) c5977tlrl c5977tlrr
noncomputable def c5977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 90209360693) c5977tll c5977tlr
noncomputable def c5977trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x55bdb66dbac6ab6ad000038ca055bd966dbac6ab6adb66dbac66f6adb66dbac6055bd00e5bac6ab6ad966dbac66f6ad00009ac6ab6ad00e5bac66f6ad00e5bac66f6ad966dbac6
noncomputable def c5977trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2ad1cb36ee6ab6adb66d98da6f6adb66d98da055bdb66d98daab6ad966d98da6f6ad966d98daab6ad00e598da6f6ad00e598da055bd00e598da055bd966d98da
noncomputable def c5977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1960072750053578) c5977trll c5977trlr
noncomputable def c5977trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2ad00072caf6d5b5cdb366eeed5b5cdb366eeab7b5cdb366ee6d5b51cb366eeed5b51cb366ee6d5b5000726eeed5b5000726eeab7b5000726eeab7b51cb366ee
noncomputable def c5977trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2adcdb36cf7ab7b5cdb36cb7000001cb36cd700000cdb36cd7ab7b51cb36cb76d5b5cdb36cb7ed5b500072cb76d5b51cb36cb7ed5b51cb36cb7ed5b5cdb36cb7
noncomputable def c5977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1923823226530999) c5977trrl c5977trrr
noncomputable def c5977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2945503686374) c5977trl c5977trr
noncomputable def c5977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3015603912743622) c5977tl c5977tr
noncomputable def c5977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xb66d9966d900e59cdb361cb36000720000300000), (unpackWindows 10 4 5 0x55bdab7b5ed5b56d5b5000156f6adab6ad002ad055ab00000), c5977t⟩
theorem c5977tlll_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tlll.values = true := by
  decide +kernel
theorem c5977tllr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tllr.values = true := by
  decide +kernel
theorem c5977tll_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1923806527712740) c5977tlll c5977tllr (by decide +kernel) c5977tlll_closed c5977tllr_closed
theorem c5977tlrl_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tlrl.values = true := by
  decide +kernel
theorem c5977tlrr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tlrr.values = true := by
  decide +kernel
theorem c5977tlr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3015603912704898) c5977tlrl c5977tlrr (by decide +kernel) c5977tlrl_closed c5977tlrr_closed
theorem c5977tl_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 90209360693) c5977tll c5977tlr (by decide +kernel) c5977tll_closed c5977tlr_closed
theorem c5977trll_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trll.values = true := by
  decide +kernel
theorem c5977trlr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trlr.values = true := by
  decide +kernel
theorem c5977trl_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1960072750053578) c5977trll c5977trlr (by decide +kernel) c5977trll_closed c5977trlr_closed
theorem c5977trrl_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trrl.values = true := by
  decide +kernel
theorem c5977trrr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trrr.values = true := by
  decide +kernel
theorem c5977trr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1923823226530999) c5977trrl c5977trrr (by decide +kernel) c5977trrl_closed c5977trrr_closed
theorem c5977tr_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2945503686374) c5977trl c5977trr (by decide +kernel) c5977trl_closed c5977trr_closed
theorem c5977t_closed : every (GhostNGram.checkLocal c5977M c5977S 3) c5977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3015603912743622) c5977tl c5977tr (by decide +kernel) c5977tl_closed c5977tr_closed
noncomputable def c5977 : VerifiedNonhalting4 := ⟨c5977M,
  GhostNGram.check_neverHalts c5977M c5977S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5977t_closed)⟩
noncomputable def c5978M : Machine 4 := unpackMachine4 23083439577
noncomputable def c5978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340f1f3f0ffcfff0ccd
noncomputable def c5978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5978tll c5978tlr
noncomputable def c5978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f2fcc80f2f3cbff2
noncomputable def c5978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33fbcfe0ffbffe
noncomputable def c5978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5978trl c5978trr
noncomputable def c5978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5978tl c5978tr
noncomputable def c5978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5978t⟩
theorem c5978tll_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978tll.values = true := by
  decide +kernel
theorem c5978tlr_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978tlr.values = true := by
  decide +kernel
theorem c5978tl_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5978tll c5978tlr (by decide +kernel) c5978tll_closed c5978tlr_closed
theorem c5978trl_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978trl.values = true := by
  decide +kernel
theorem c5978trr_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978trr.values = true := by
  decide +kernel
theorem c5978tr_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5978trl c5978trr (by decide +kernel) c5978trl_closed c5978trr_closed
theorem c5978t_closed : every (GhostNGram.checkLocal c5978M c5978S 1) c5978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5978tl c5978tr (by decide +kernel) c5978tl_closed c5978tr_closed
noncomputable def c5978 : VerifiedNonhalting4 := ⟨c5978M,
  GhostNGram.check_neverHalts c5978M c5978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5978t_closed)⟩
noncomputable def c5979M : Machine 4 := unpackMachine4 2603479577
noncomputable def c5979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c30f0f3031
noncomputable def c5979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe0ffbc3e33cbcf20fc8cfe
noncomputable def c5979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5979tl c5979tr
noncomputable def c5979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5979t⟩
theorem c5979tl_closed : every (GhostNGram.checkLocal c5979M c5979S 1) c5979tl.values = true := by
  decide +kernel
theorem c5979tr_closed : every (GhostNGram.checkLocal c5979M c5979S 1) c5979tr.values = true := by
  decide +kernel
theorem c5979t_closed : every (GhostNGram.checkLocal c5979M c5979S 1) c5979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5979tl c5979tr (by decide +kernel) c5979tl_closed c5979tr_closed
noncomputable def c5979 : VerifiedNonhalting4 := ⟨c5979M,
  GhostNGram.check_neverHalts c5979M c5979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5979t_closed)⟩
noncomputable def c5980M : Machine 4 := unpackMachine4 15403479577
noncomputable def c5980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffbc3f33f83f2f0fbcfef3f40f133f4cfc00c3c30f0c7c32
noncomputable def c5980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5980t⟩
theorem c5980t_closed : every (GhostNGram.checkLocal c5980M c5980S 1) c5980t.values = true := by
  decide +kernel
noncomputable def c5980 : VerifiedNonhalting4 := ⟨c5980M,
  GhostNGram.check_neverHalts c5980M c5980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5980t_closed)⟩
noncomputable def c5981M : Machine 4 := unpackMachine4 1323519577
noncomputable def c5981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc80f133f7cfdc3f0cfc00c3c3003f3cfc
noncomputable def c5981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffe0f3cfcff3f83feffcbc3e33f8ffe
noncomputable def c5981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5981tl c5981tr
noncomputable def c5981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5981t⟩
theorem c5981tl_closed : every (GhostNGram.checkLocal c5981M c5981S 1) c5981tl.values = true := by
  decide +kernel
theorem c5981tr_closed : every (GhostNGram.checkLocal c5981M c5981S 1) c5981tr.values = true := by
  decide +kernel
theorem c5981t_closed : every (GhostNGram.checkLocal c5981M c5981S 1) c5981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5981tl c5981tr (by decide +kernel) c5981tl_closed c5981tr_closed
noncomputable def c5981 : VerifiedNonhalting4 := ⟨c5981M,
  GhostNGram.check_neverHalts c5981M c5981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5981t_closed)⟩
noncomputable def c5982M : Machine 4 := unpackMachine4 3883519577
noncomputable def c5982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3f7c32cfc80f1c3c4cfc00c3c30f3f0cfd
noncomputable def c5982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3ffbffecf3fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c5982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c5982tl c5982tr
noncomputable def c5982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5982t⟩
theorem c5982tl_closed : every (GhostNGram.checkLocal c5982M c5982S 1) c5982tl.values = true := by
  decide +kernel
theorem c5982tr_closed : every (GhostNGram.checkLocal c5982M c5982S 1) c5982tr.values = true := by
  decide +kernel
theorem c5982t_closed : every (GhostNGram.checkLocal c5982M c5982S 1) c5982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c5982tl c5982tr (by decide +kernel) c5982tl_closed c5982tr_closed
noncomputable def c5982 : VerifiedNonhalting4 := ⟨c5982M,
  GhostNGram.check_neverHalts c5982M c5982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5982t_closed)⟩
noncomputable def c5983M : Machine 4 := unpackMachine4 7723519577
noncomputable def c5983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c5983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f4ffcfcf0cfcf3f3ffc
noncomputable def c5983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c5983tll c5983tlr
noncomputable def c5983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2f0cbf3203c83f2
noncomputable def c5983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3c3fe03f8cfef3f8ffe
noncomputable def c5983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c5983trl c5983trr
noncomputable def c5983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5983tl c5983tr
noncomputable def c5983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5983t⟩
theorem c5983tll_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983tll.values = true := by
  decide +kernel
theorem c5983tlr_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983tlr.values = true := by
  decide +kernel
theorem c5983tl_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c5983tll c5983tlr (by decide +kernel) c5983tll_closed c5983tlr_closed
theorem c5983trl_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983trl.values = true := by
  decide +kernel
theorem c5983trr_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983trr.values = true := by
  decide +kernel
theorem c5983tr_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c5983trl c5983trr (by decide +kernel) c5983trl_closed c5983trr_closed
theorem c5983t_closed : every (GhostNGram.checkLocal c5983M c5983S 1) c5983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5983tl c5983tr (by decide +kernel) c5983tl_closed c5983tr_closed
noncomputable def c5983 : VerifiedNonhalting4 := ⟨c5983M,
  GhostNGram.check_neverHalts c5983M c5983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5983t_closed)⟩
noncomputable def c5984M : Machine 4 := unpackMachine4 9003519577
noncomputable def c5984tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b4800389d002638daab66bcdab67d40000000ca040005ab6281000f6ad9a526bc80037c4000000006016938000180000e000da526bc8e367d4
noncomputable def c5984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26000d6d9735800048e000001b667800056cd99e00000194e0800056c538200276adaab66b9dab6aad9ad20000e08135800048e
noncomputable def c5984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661149797037) c5984tll c5984tlr
noncomputable def c5984trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735806f9e604d71b3e798135d6d5cda5cd75b57368135806f9e65cd601c7368135c6d5cda9ae6000d6fa6b98e365be9ae76ad96f9735c6d5cda
noncomputable def c5984trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cd75b56d3d735c6d5b4f00015b56d3c135d6d5b4f5cd601c6c9c00046d5b4f04d75b3e799735d6cf9e604d601c6c9c135c6d5b4f
noncomputable def c5984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594983512550) c5984trl c5984trr
noncomputable def c5984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2645255606) c5984tl c5984tr
noncomputable def c5984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad871b56d58daa01c40018000), (unpackWindows 6 3 5 0x26b980135cd609ae6b48000), c5984t⟩
theorem c5984tll_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984tll.values = true := by
  decide +kernel
theorem c5984tlr_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984tlr.values = true := by
  decide +kernel
theorem c5984tl_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661149797037) c5984tll c5984tlr (by decide +kernel) c5984tll_closed c5984tlr_closed
theorem c5984trl_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984trl.values = true := by
  decide +kernel
theorem c5984trr_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984trr.values = true := by
  decide +kernel
theorem c5984tr_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594983512550) c5984trl c5984trr (by decide +kernel) c5984trl_closed c5984trr_closed
theorem c5984t_closed : every (GhostNGram.checkLocal c5984M c5984S 2) c5984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2645255606) c5984tl c5984tr (by decide +kernel) c5984tl_closed c5984tr_closed
noncomputable def c5984 : VerifiedNonhalting4 := ⟨c5984M,
  GhostNGram.check_neverHalts c5984M c5984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5984t_closed)⟩
noncomputable def c5985M : Machine 4 := unpackMachine4 10283519577
noncomputable def c5985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc8f03e0cfcbf03200fc8f3f23c3f7f0fc003c430fc000c3f0303c3f3f0fd
noncomputable def c5985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffcff833fe3cff833cffc3f830fe3c3f8ff3e03cf83f3effcf803fe
noncomputable def c5985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c5985tl c5985tr
noncomputable def c5985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5985t⟩
theorem c5985tl_closed : every (GhostNGram.checkLocal c5985M c5985S 2) c5985tl.values = true := by
  decide +kernel
theorem c5985tr_closed : every (GhostNGram.checkLocal c5985M c5985S 2) c5985tr.values = true := by
  decide +kernel
theorem c5985t_closed : every (GhostNGram.checkLocal c5985M c5985S 2) c5985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c5985tl c5985tr (by decide +kernel) c5985tl_closed c5985tr_closed
noncomputable def c5985 : VerifiedNonhalting4 := ⟨c5985M,
  GhostNGram.check_neverHalts c5985M c5985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5985t_closed)⟩
noncomputable def c5986M : Machine 4 := unpackMachine4 14123519577
noncomputable def c5986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdf0cbcfc00c3c3033f00f1
noncomputable def c5986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c5986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5986tl c5986tr
noncomputable def c5986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5986t⟩
theorem c5986tl_closed : every (GhostNGram.checkLocal c5986M c5986S 1) c5986tl.values = true := by
  decide +kernel
theorem c5986tr_closed : every (GhostNGram.checkLocal c5986M c5986S 1) c5986tr.values = true := by
  decide +kernel
theorem c5986t_closed : every (GhostNGram.checkLocal c5986M c5986S 1) c5986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5986tl c5986tr (by decide +kernel) c5986tl_closed c5986tr_closed
noncomputable def c5986 : VerifiedNonhalting4 := ⟨c5986M,
  GhostNGram.check_neverHalts c5986M c5986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5986t_closed)⟩
noncomputable def c5987M : Machine 4 := unpackMachine4 15403519577
noncomputable def c5987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffbc3e33f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5987t⟩
theorem c5987t_closed : every (GhostNGram.checkLocal c5987M c5987S 1) c5987t.values = true := by
  decide +kernel
noncomputable def c5987 : VerifiedNonhalting4 := ⟨c5987M,
  GhostNGram.check_neverHalts c5987M c5987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5987t_closed)⟩
noncomputable def c5988M : Machine 4 := unpackMachine4 16683519577
noncomputable def c5988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3fbc3e33f83fef0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5988t⟩
theorem c5988t_closed : every (GhostNGram.checkLocal c5988M c5988S 1) c5988t.values = true := by
  decide +kernel
noncomputable def c5988 : VerifiedNonhalting4 := ⟨c5988M,
  GhostNGram.check_neverHalts c5988M c5988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5988t_closed)⟩
noncomputable def c5989M : Machine 4 := unpackMachine4 20523519577
noncomputable def c5989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f03fc00c3c300fc0ffc
noncomputable def c5989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fcbc3e33f8ffe
noncomputable def c5989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5989tl c5989tr
noncomputable def c5989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5989t⟩
theorem c5989tl_closed : every (GhostNGram.checkLocal c5989M c5989S 1) c5989tl.values = true := by
  decide +kernel
theorem c5989tr_closed : every (GhostNGram.checkLocal c5989M c5989S 1) c5989tr.values = true := by
  decide +kernel
theorem c5989t_closed : every (GhostNGram.checkLocal c5989M c5989S 1) c5989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5989tl c5989tr (by decide +kernel) c5989tl_closed c5989tr_closed
noncomputable def c5989 : VerifiedNonhalting4 := ⟨c5989M,
  GhostNGram.check_neverHalts c5989M c5989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5989t_closed)⟩
noncomputable def c5990M : Machine 4 := unpackMachine4 21803519577
noncomputable def c5990tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x277adeab66bc8e37abd9ad2000e2772f4800389d002638deab4003deb76940000000ca05e938000180000000006016938000180000e000da500005eb7281
noncomputable def c5990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56ed99e0026000d6d8135800048e7e5e0001238000006d99ecbd20000e0800000653829af37adeaf72fcdeb7abd9ad20000e0800056e5382
noncomputable def c5990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503768697533) c5990tll c5990tlr
noncomputable def c5990trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d75bd7379797d6f5cde04d71bd7379797c6f5cde7e5f1bd737b2fcdeb77d65e5e01c737b2fc8e377d6cbf2000df1a6bc8e377d69af37addf59f978071cde
noncomputable def c5990trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1797d6f5be77e5f5bd6f9d797c6f5be77e5f1bd6f9c135d6f5be700011bd6f3c00056f5bcf04d601c6e9d7978071ba77e5e01c6e9c135c6f5be7
noncomputable def c5990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171062934750) c5990trl c5990trr
noncomputable def c5990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2649454006) c5990tl c5990tr
noncomputable def c5990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc71bd6f58dea01c40018000), (unpackWindows 9 3 5 0x65f99af2004df97af2f04d797a66b48000), c5990t⟩
theorem c5990tll_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990tll.values = true := by
  decide +kernel
theorem c5990tlr_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990tlr.values = true := by
  decide +kernel
theorem c5990tl_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503768697533) c5990tll c5990tlr (by decide +kernel) c5990tll_closed c5990tlr_closed
theorem c5990trl_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990trl.values = true := by
  decide +kernel
theorem c5990trr_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990trr.values = true := by
  decide +kernel
theorem c5990tr_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171062934750) c5990trl c5990trr (by decide +kernel) c5990trl_closed c5990trr_closed
theorem c5990t_closed : every (GhostNGram.checkLocal c5990M c5990S 2) c5990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2649454006) c5990tl c5990tr (by decide +kernel) c5990tl_closed c5990tr_closed
noncomputable def c5990 : VerifiedNonhalting4 := ⟨c5990M,
  GhostNGram.check_neverHalts c5990M c5990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5990t_closed)⟩
noncomputable def c5991M : Machine 4 := unpackMachine4 23083519577
noncomputable def c5991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdf0c8ffc00c3c3033f00f1
noncomputable def c5991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c5991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5991tl c5991tr
noncomputable def c5991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5991t⟩
theorem c5991tl_closed : every (GhostNGram.checkLocal c5991M c5991S 1) c5991tl.values = true := by
  decide +kernel
theorem c5991tr_closed : every (GhostNGram.checkLocal c5991M c5991S 1) c5991tr.values = true := by
  decide +kernel
theorem c5991t_closed : every (GhostNGram.checkLocal c5991M c5991S 1) c5991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5991tl c5991tr (by decide +kernel) c5991tl_closed c5991tr_closed
noncomputable def c5991 : VerifiedNonhalting4 := ⟨c5991M,
  GhostNGram.check_neverHalts c5991M c5991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5991t_closed)⟩
noncomputable def c5992M : Machine 4 := unpackMachine4 3950567577
noncomputable def c5992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c5992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3feffcb03e0ff8ffe
noncomputable def c5992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5992tl c5992tr
noncomputable def c5992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5992t⟩
theorem c5992tl_closed : every (GhostNGram.checkLocal c5992M c5992S 1) c5992tl.values = true := by
  decide +kernel
theorem c5992tr_closed : every (GhostNGram.checkLocal c5992M c5992S 1) c5992tr.values = true := by
  decide +kernel
theorem c5992t_closed : every (GhostNGram.checkLocal c5992M c5992S 1) c5992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5992tl c5992tr (by decide +kernel) c5992tl_closed c5992tr_closed
noncomputable def c5992 : VerifiedNonhalting4 := ⟨c5992M,
  GhostNGram.check_neverHalts c5992M c5992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5992t_closed)⟩
noncomputable def c5993M : Machine 4 := unpackMachine4 4142567577
noncomputable def c5993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c5993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc00cc03333fffe0ffb3fe3ff8003
noncomputable def c5993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c5993tl c5993tr
noncomputable def c5993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5993t⟩
theorem c5993tl_closed : every (GhostNGram.checkLocal c5993M c5993S 1) c5993tl.values = true := by
  decide +kernel
theorem c5993tr_closed : every (GhostNGram.checkLocal c5993M c5993S 1) c5993tr.values = true := by
  decide +kernel
theorem c5993t_closed : every (GhostNGram.checkLocal c5993M c5993S 1) c5993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c5993tl c5993tr (by decide +kernel) c5993tl_closed c5993tr_closed
noncomputable def c5993 : VerifiedNonhalting4 := ⟨c5993M,
  GhostNGram.check_neverHalts c5993M c5993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5993t_closed)⟩
noncomputable def c5994M : Machine 4 := unpackMachine4 4398567577
noncomputable def c5994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c5994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cffec0f83fecffbffe
noncomputable def c5994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c5994tl c5994tr
noncomputable def c5994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5994t⟩
theorem c5994tl_closed : every (GhostNGram.checkLocal c5994M c5994S 1) c5994tl.values = true := by
  decide +kernel
theorem c5994tr_closed : every (GhostNGram.checkLocal c5994M c5994S 1) c5994tr.values = true := by
  decide +kernel
theorem c5994t_closed : every (GhostNGram.checkLocal c5994M c5994S 1) c5994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c5994tl c5994tr (by decide +kernel) c5994tl_closed c5994tr_closed
noncomputable def c5994 : VerifiedNonhalting4 := ⟨c5994M,
  GhostNGram.check_neverHalts c5994M c5994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5994t_closed)⟩
noncomputable def c5995M : Machine 4 := unpackMachine4 4782567577
noncomputable def c5995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c5995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fffe0ffb3fe3ff8c33
noncomputable def c5995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c5995tl c5995tr
noncomputable def c5995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5995t⟩
theorem c5995tl_closed : every (GhostNGram.checkLocal c5995M c5995S 1) c5995tl.values = true := by
  decide +kernel
theorem c5995tr_closed : every (GhostNGram.checkLocal c5995M c5995S 1) c5995tr.values = true := by
  decide +kernel
theorem c5995t_closed : every (GhostNGram.checkLocal c5995M c5995S 1) c5995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c5995tl c5995tr (by decide +kernel) c5995tl_closed c5995tr_closed
noncomputable def c5995 : VerifiedNonhalting4 := ⟨c5995M,
  GhostNGram.check_neverHalts c5995M c5995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5995t_closed)⟩
noncomputable def c5996M : Machine 4 := unpackMachine4 4910567577
noncomputable def c5996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8cfc00c00fcc3f3cfc
noncomputable def c5996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c33333f3feffcb03e0ff8ffe
noncomputable def c5996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5996tl c5996tr
noncomputable def c5996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5996t⟩
theorem c5996tl_closed : every (GhostNGram.checkLocal c5996M c5996S 1) c5996tl.values = true := by
  decide +kernel
theorem c5996tr_closed : every (GhostNGram.checkLocal c5996M c5996S 1) c5996tr.values = true := by
  decide +kernel
theorem c5996t_closed : every (GhostNGram.checkLocal c5996M c5996S 1) c5996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5996tl c5996tr (by decide +kernel) c5996tl_closed c5996tr_closed
noncomputable def c5996 : VerifiedNonhalting4 := ⟨c5996M,
  GhostNGram.check_neverHalts c5996M c5996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5996t_closed)⟩
noncomputable def c5997M : Machine 4 := unpackMachine4 5102567577
noncomputable def c5997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff203c70f100c0cfcf3f03f2
noncomputable def c5997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fffe0ffb3fe3ff8c33
noncomputable def c5997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c5997tl c5997tr
noncomputable def c5997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5997t⟩
theorem c5997tl_closed : every (GhostNGram.checkLocal c5997M c5997S 1) c5997tl.values = true := by
  decide +kernel
theorem c5997tr_closed : every (GhostNGram.checkLocal c5997M c5997S 1) c5997tr.values = true := by
  decide +kernel
theorem c5997t_closed : every (GhostNGram.checkLocal c5997M c5997S 1) c5997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c5997tl c5997tr (by decide +kernel) c5997tl_closed c5997tr_closed
noncomputable def c5997 : VerifiedNonhalting4 := ⟨c5997M,
  GhostNGram.check_neverHalts c5997M c5997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5997t_closed)⟩
noncomputable def c5998M : Machine 4 := unpackMachine4 5294567577
noncomputable def c5998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203cb0f20fc803103c4cfc00c0c3cf3f30f1
noncomputable def c5998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303cffefff83fe03fb0fecff8003
noncomputable def c5998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5998tl c5998tr
noncomputable def c5998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5998t⟩
theorem c5998tl_closed : every (GhostNGram.checkLocal c5998M c5998S 1) c5998tl.values = true := by
  decide +kernel
theorem c5998tr_closed : every (GhostNGram.checkLocal c5998M c5998S 1) c5998tr.values = true := by
  decide +kernel
theorem c5998t_closed : every (GhostNGram.checkLocal c5998M c5998S 1) c5998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5998tl c5998tr (by decide +kernel) c5998tl_closed c5998tr_closed
noncomputable def c5998 : VerifiedNonhalting4 := ⟨c5998M,
  GhostNGram.check_neverHalts c5998M c5998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5998t_closed)⟩
noncomputable def c5999M : Machine 4 := unpackMachine4 5550567577
noncomputable def c5999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c5999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c5999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5999tl c5999tr
noncomputable def c5999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5999t⟩
theorem c5999tl_closed : every (GhostNGram.checkLocal c5999M c5999S 1) c5999tl.values = true := by
  decide +kernel
theorem c5999tr_closed : every (GhostNGram.checkLocal c5999M c5999S 1) c5999tr.values = true := by
  decide +kernel
theorem c5999t_closed : every (GhostNGram.checkLocal c5999M c5999S 1) c5999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5999tl c5999tr (by decide +kernel) c5999tl_closed c5999tr_closed
noncomputable def c5999 : VerifiedNonhalting4 := ⟨c5999M,
  GhostNGram.check_neverHalts c5999M c5999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5999t_closed)⟩
noncomputable def c6000M : Machine 4 := unpackMachine4 5934567577
noncomputable def c6000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff203f83f2cfc8ff230c40f100c0cfcf3f30f1
noncomputable def c6000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccffff80330ffb3fe3ffb033
noncomputable def c6000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c6000tl c6000tr
noncomputable def c6000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6000t⟩
theorem c6000tl_closed : every (GhostNGram.checkLocal c6000M c6000S 1) c6000tl.values = true := by
  decide +kernel
theorem c6000tr_closed : every (GhostNGram.checkLocal c6000M c6000S 1) c6000tr.values = true := by
  decide +kernel
theorem c6000t_closed : every (GhostNGram.checkLocal c6000M c6000S 1) c6000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c6000tl c6000tr (by decide +kernel) c6000tl_closed c6000tr_closed
noncomputable def c6000 : VerifiedNonhalting4 := ⟨c6000M,
  GhostNGram.check_neverHalts c6000M c6000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6000t_closed)⟩
noncomputable def c6001M : Machine 4 := unpackMachine4 6190567577
noncomputable def c6001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13ff3ffc33f003003c30f0f3f30f1
noncomputable def c6001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c6001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c6001tl c6001tr
noncomputable def c6001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c6001t⟩
theorem c6001tl_closed : every (GhostNGram.checkLocal c6001M c6001S 1) c6001tl.values = true := by
  decide +kernel
theorem c6001tr_closed : every (GhostNGram.checkLocal c6001M c6001S 1) c6001tr.values = true := by
  decide +kernel
theorem c6001t_closed : every (GhostNGram.checkLocal c6001M c6001S 1) c6001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c6001tl c6001tr (by decide +kernel) c6001tl_closed c6001tr_closed
noncomputable def c6001 : VerifiedNonhalting4 := ⟨c6001M,
  GhostNGram.check_neverHalts c6001M c6001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6001t_closed)⟩
noncomputable def c6002M : Machine 4 := unpackMachine4 14126719577
noncomputable def c6002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c6002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ff8ffefff8cff
noncomputable def c6002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c6002tl c6002tr
noncomputable def c6002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6002t⟩
theorem c6002tl_closed : every (GhostNGram.checkLocal c6002M c6002S 1) c6002tl.values = true := by
  decide +kernel
theorem c6002tr_closed : every (GhostNGram.checkLocal c6002M c6002S 1) c6002tr.values = true := by
  decide +kernel
theorem c6002t_closed : every (GhostNGram.checkLocal c6002M c6002S 1) c6002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c6002tl c6002tr (by decide +kernel) c6002tl_closed c6002tr_closed
noncomputable def c6002 : VerifiedNonhalting4 := ⟨c6002M,
  GhostNGram.check_neverHalts c6002M c6002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6002t_closed)⟩
noncomputable def c6003M : Machine 4 := unpackMachine4 16750567577
noncomputable def c6003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fc8cf1f3c4cfc00c303003c7c3e
noncomputable def c6003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6003t⟩
theorem c6003t_closed : every (GhostNGram.checkLocal c6003M c6003S 1) c6003t.values = true := by
  decide +kernel
noncomputable def c6003 : VerifiedNonhalting4 := ⟨c6003M,
  GhostNGram.check_neverHalts c6003M c6003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6003t_closed)⟩
noncomputable def c6004M : Machine 4 := unpackMachine4 16942567577
noncomputable def c6004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c6004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffffe0ffb3fe3ff8003
noncomputable def c6004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c6004tl c6004tr
noncomputable def c6004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6004t⟩
theorem c6004tl_closed : every (GhostNGram.checkLocal c6004M c6004S 1) c6004tl.values = true := by
  decide +kernel
theorem c6004tr_closed : every (GhostNGram.checkLocal c6004M c6004S 1) c6004tr.values = true := by
  decide +kernel
theorem c6004t_closed : every (GhostNGram.checkLocal c6004M c6004S 1) c6004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c6004tl c6004tr (by decide +kernel) c6004tl_closed c6004tr_closed
noncomputable def c6004 : VerifiedNonhalting4 := ⟨c6004M,
  GhostNGram.check_neverHalts c6004M c6004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6004t_closed)⟩
noncomputable def c6005M : Machine 4 := unpackMachine4 17198567577
noncomputable def c6005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f83fef00c3f200c0cfc03c4c3e
noncomputable def c6005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6005t⟩
theorem c6005t_closed : every (GhostNGram.checkLocal c6005M c6005S 1) c6005t.values = true := by
  decide +kernel
noncomputable def c6005 : VerifiedNonhalting4 := ⟨c6005M,
  GhostNGram.check_neverHalts c6005M c6005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6005t_closed)⟩
noncomputable def c6006M : Machine 4 := unpackMachine4 17582567577
noncomputable def c6006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cc3f200c0cfc03c7c3e
noncomputable def c6006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6006t⟩
theorem c6006t_closed : every (GhostNGram.checkLocal c6006M c6006S 1) c6006t.values = true := by
  decide +kernel
noncomputable def c6006 : VerifiedNonhalting4 := ⟨c6006M,
  GhostNGram.check_neverHalts c6006M c6006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6006t_closed)⟩
noncomputable def c6007M : Machine 4 := unpackMachine4 17710567577
noncomputable def c6007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0cc3f2f0fbcfc00c0cfc03c43fe
noncomputable def c6007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6007t⟩
theorem c6007t_closed : every (GhostNGram.checkLocal c6007M c6007S 1) c6007t.values = true := by
  decide +kernel
noncomputable def c6007 : VerifiedNonhalting4 := ⟨c6007M,
  GhostNGram.check_neverHalts c6007M c6007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6007t_closed)⟩
noncomputable def c6008M : Machine 4 := unpackMachine4 17902567577
noncomputable def c6008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0ffbc3333fc3f200c0cfc03c7c3e
noncomputable def c6008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6008t⟩
theorem c6008t_closed : every (GhostNGram.checkLocal c6008M c6008S 1) c6008t.values = true := by
  decide +kernel
noncomputable def c6008 : VerifiedNonhalting4 := ⟨c6008M,
  GhostNGram.check_neverHalts c6008M c6008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6008t_closed)⟩
noncomputable def c6009M : Machine 4 := unpackMachine4 18094567577
noncomputable def c6009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc03f3c80f133c8cfc00c3c3cc0c43f2
noncomputable def c6009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6009t⟩
theorem c6009t_closed : every (GhostNGram.checkLocal c6009M c6009S 1) c6009t.values = true := by
  decide +kernel
noncomputable def c6009 : VerifiedNonhalting4 := ⟨c6009M,
  GhostNGram.check_neverHalts c6009M c6009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6009t_closed)⟩
noncomputable def c6010M : Machine 4 := unpackMachine4 18734567577
noncomputable def c6010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcfe0ffbc3303c43f200c0cfcf0c4cfe
noncomputable def c6010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6010t⟩
theorem c6010t_closed : every (GhostNGram.checkLocal c6010M c6010S 1) c6010t.values = true := by
  decide +kernel
noncomputable def c6010 : VerifiedNonhalting4 := ⟨c6010M,
  GhostNGram.check_neverHalts c6010M c6010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6010t_closed)⟩
noncomputable def c6011M : Machine 4 := unpackMachine4 24558567577
noncomputable def c6011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3f203f8ffc00c0cfc03c43fe
noncomputable def c6011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6011t⟩
theorem c6011t_closed : every (GhostNGram.checkLocal c6011M c6011S 1) c6011t.values = true := by
  decide +kernel
noncomputable def c6011 : VerifiedNonhalting4 := ⟨c6011M,
  GhostNGram.check_neverHalts c6011M c6011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6011t_closed)⟩
noncomputable def c6012M : Machine 4 := unpackMachine4 25198567577
noncomputable def c6012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0ff83f233f8ffc00c0cfc03c4ffe
noncomputable def c6012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6012t⟩
theorem c6012t_closed : every (GhostNGram.checkLocal c6012M c6012S 1) c6012t.values = true := by
  decide +kernel
noncomputable def c6012 : VerifiedNonhalting4 := ⟨c6012M,
  GhostNGram.check_neverHalts c6012M c6012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6012t_closed)⟩
noncomputable def c6013M : Machine 4 := unpackMachine4 14398567577
noncomputable def c6013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c6013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6013t⟩
theorem c6013t_closed : every (GhostNGram.checkLocal c6013M c6013S 1) c6013t.values = true := by
  decide +kernel
noncomputable def c6013 : VerifiedNonhalting4 := ⟨c6013M,
  GhostNGram.check_neverHalts c6013M c6013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6013t_closed)⟩
noncomputable def c6014M : Machine 4 := unpackMachine4 16958567577
noncomputable def c6014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0ff8ffe0f0c3f230f8ffc00c0cfc03c4cfe
noncomputable def c6014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6014t⟩
theorem c6014t_closed : every (GhostNGram.checkLocal c6014M c6014S 1) c6014t.values = true := by
  decide +kernel
noncomputable def c6014 : VerifiedNonhalting4 := ⟨c6014M,
  GhostNGram.check_neverHalts c6014M c6014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6014t_closed)⟩
noncomputable def c6015M : Machine 4 := unpackMachine4 830583577
noncomputable def c6015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30337000d003c700f13003730fc000c7303c000c0303c0c3f30031
noncomputable def c6015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f200fcb00f2fcf3400f2303c833cdccf34f0cd0c33730cdfc334f3cd
noncomputable def c6015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c6015tll c6015tlr
noncomputable def c6015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcfc3fec0ff8c3fe00fccc0fef03f800fe30fcbc3f2c03f803fe
noncomputable def c6015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3f30cfcf33f3fcfcccff3
noncomputable def c6015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c6015trl c6015trr
noncomputable def c6015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c6015tl c6015tr
noncomputable def c6015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c6015t⟩
theorem c6015tll_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015tll.values = true := by
  decide +kernel
theorem c6015tlr_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015tlr.values = true := by
  decide +kernel
theorem c6015tl_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c6015tll c6015tlr (by decide +kernel) c6015tll_closed c6015tlr_closed
theorem c6015trl_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015trl.values = true := by
  decide +kernel
theorem c6015trr_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015trr.values = true := by
  decide +kernel
theorem c6015tr_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c6015trl c6015trr (by decide +kernel) c6015trl_closed c6015trr_closed
theorem c6015t_closed : every (GhostNGram.checkLocal c6015M c6015S 2) c6015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c6015tl c6015tr (by decide +kernel) c6015tl_closed c6015tr_closed
noncomputable def c6015 : VerifiedNonhalting4 := ⟨c6015M,
  GhostNGram.check_neverHalts c6015M c6015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6015t_closed)⟩
noncomputable def c6016M : Machine 4 := unpackMachine4 830591577
noncomputable def c6016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc032f0334f0cd0cf37300dfc03430fc000c33030003c4c0cd
noncomputable def c6016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f303fccf0f3fc3cc33f300ff8c0f3c00fbc03e303fbc0f3
noncomputable def c6016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c6016tl c6016tr
noncomputable def c6016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c6016t⟩
theorem c6016tl_closed : every (GhostNGram.checkLocal c6016M c6016S 2) c6016tl.values = true := by
  decide +kernel
theorem c6016tr_closed : every (GhostNGram.checkLocal c6016M c6016S 2) c6016tr.values = true := by
  decide +kernel
theorem c6016t_closed : every (GhostNGram.checkLocal c6016M c6016S 2) c6016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c6016tl c6016tr (by decide +kernel) c6016tl_closed c6016tr_closed
noncomputable def c6016 : VerifiedNonhalting4 := ⟨c6016M,
  GhostNGram.check_neverHalts c6016M c6016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6016t_closed)⟩
noncomputable def c6017M : Machine 4 := unpackMachine4 12414567577
noncomputable def c6017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3330fcc3fe3fc8cfe3ff8cf2fff00f1f3f0030f0f0cfc3ff03f2
noncomputable def c6017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6017t⟩
theorem c6017t_closed : every (GhostNGram.checkLocal c6017M c6017S 1) c6017t.values = true := by
  decide +kernel
noncomputable def c6017 : VerifiedNonhalting4 := ⟨c6017M,
  GhostNGram.check_neverHalts c6017M c6017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6017t_closed)⟩
noncomputable def c6018M : Machine 4 := unpackMachine4 15038567577
noncomputable def c6018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c6018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6018t⟩
theorem c6018t_closed : every (GhostNGram.checkLocal c6018M c6018S 1) c6018t.values = true := by
  decide +kernel
noncomputable def c6018 : VerifiedNonhalting4 := ⟨c6018M,
  GhostNGram.check_neverHalts c6018M c6018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6018t_closed)⟩
noncomputable def c6019M : Machine 4 := unpackMachine4 17598567577
noncomputable def c6019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c6019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6019t⟩
theorem c6019t_closed : every (GhostNGram.checkLocal c6019M c6019S 1) c6019t.values = true := by
  decide +kernel
noncomputable def c6019 : VerifiedNonhalting4 := ⟨c6019M,
  GhostNGram.check_neverHalts c6019M c6019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6019t_closed)⟩
noncomputable def c6020M : Machine 4 := unpackMachine4 1486567597
noncomputable def c6020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03383c3003c0f100c00fc33f03f2
noncomputable def c6020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6020t⟩
theorem c6020t_closed : every (GhostNGram.checkLocal c6020M c6020S 1) c6020t.values = true := by
  decide +kernel
noncomputable def c6020 : VerifiedNonhalting4 := ⟨c6020M,
  GhostNGram.check_neverHalts c6020M c6020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6020t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
