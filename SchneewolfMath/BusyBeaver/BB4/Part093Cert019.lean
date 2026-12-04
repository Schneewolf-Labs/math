import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1908M : Machine 4 := unpackMachine4 25190240677
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201cdf203b6f3009cb66dbcccdf2d9b6f3337c800089c00000000600002000058c03f2000227009c80edbcc
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bcdb3cb64e6e76cf2daf9b9db3cb64e6f36cf2d939b8007cb67e620000e0af988000382001e001f2daf9b8007cb6
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c9db36df000076ceafc0fc80076c7cdf2001db1c0004db3aa7001336cf3580003675483000003b5e4c00200076af
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679c004b66d9e74e6ed9b679d39b80ed9e7027336cdb7f37ccdb36df001e03b679ef9b80ed9e7
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538144671455) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239104726) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 9 3 5 0x66f903f204e6f9ba737001e00240020000), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538144671455) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239104726) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 25350240677
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3040fc1003040ffc33ff030c100ff0c03c303f00ff0000c0c030000f0c3fc
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303fc33f3cff3803f3ccfcc33ceccf3830cecc0cb300ecc3383fce
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 25359840677
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf380fc10c0c830ce00ff00ffc000c00ff0000f000c1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff003fcc0ff30ffc3ff30c3cc03f30cfccc03f
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 25388640677
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83c130cbc3203f03fc00c03f000f00c1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3f8ffefff8cff
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 25391840677
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230f83fc03043c103f0cfc00c03f000f3cfc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcfc3f33f8ffef0cc0ff
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 25446240677
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6eb8aeb1093b80ebac4bd6e03aeb1093bae2bac4bd6e0001e7000200eb9b400000000600002000048c24ee0001e700022e2b9b4
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9dea75c6eba77a8007baeadea001eeb80499d71bae9dde0000e0ab778000382000075b4804000456d20101120000e080498007bae
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x915c573c93b80075bfbd6e001d6fc0021d715cf000003ada4c0002e2b693012715c6eba77ac571baeadeb15c6eb800200075a7
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aae2b8dfadea03ae37c049ae2b8df9deab8ae37c04980eb8dfbd6e75c575c93bc5715d7bd6f15c575e77a80eb8df
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634478073303) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987851717550) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b89d715c5603ac0038000), (unpackWindows 7 3 5 0x17adc93bd6f59dea024c0020000), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634478073303) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987851717550) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 25452640677
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8c32f0c8c3e0ff00c100c003c03f03c1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3f8ffefff8cff
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 25455840677
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe00fcc30320c3f833fe03ff000c1000c0003c00ff00fc1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff3c0fc00ff0c3fc33ff
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
