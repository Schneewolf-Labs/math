import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1908M : Machine 4 := unpackMachine4 5624775217
noncomputable def c1908tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b373ccf2c68cdcf33cb1db293ccf2c4eca4f33cb1a3293ccf2c54ea4f33cb101d800232a40004f3328100016cce27400000032810000000060000066711800001388ca04003cf33cb1
noncomputable def c1908tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb28005b2c54ea0016cb13b28005b2c76cddb33cb153b76ccf2c68ca0016cb13b376ccf2c76ca5b33cb153a96ccf2c4eca5b33cb153b73ccf2c4003db33cb1a3296ccf2c68cddb33cb1
noncomputable def c1908tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766098279601) c1908tlll c1908tllr
noncomputable def c1908tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d999e77499466679dd201d999e76a80006665382000199e66780038119db200000194e08ec54f33cb93b156ccf2e76cd8016cb13b36005b2c68cd8016cb153b6005b2c40004465382
noncomputable def c1908tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66d999e67b9db666799ee651999e67b98a702d9dd201d999e67b9d4666799ee66d80b6774994602d9dd275180b677498a76679dd266d999e7749db66679dd201d80b67749db602d9dd2
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011762761170) c1908tlrl c1908tlrr
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33688743089) c1908tll c1908tlr
noncomputable def c1908trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf3ccd85c003db33617000e000d85c076000050f01d999c543c003ce23617629c0b667b99b602d99ee76d80b667b994602d99ee000e0b667b807602d99ee75180b667b8ec50000403
noncomputable def c1908trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x76d80b6693d8a702d9a4f75180b6693c07602d9a4f65180b6693d9b602d9a4f76d999e693dd466679a4f66d999e693c0766679a4f3b153ccdd1cec55b33747651999e693d8a76679a4f
noncomputable def c1908trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079647406883) c1908trll c1908trlr
noncomputable def c1908trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b296ccd99e8ca5b33667db373ccd99cecdcf33667a3373ccd99d4edcf33667db293ccd99ceca4f33667a3293ccd99ddb60000b5b75180002d6d9b60000b5b01f6002199d4ea4f33667
noncomputable def c1908trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36cd801666753b6005999cecd8016667db28005999d4ea0016667a336005999d4eddb336673b28005999e8cddb3366753a96ccd99cecddb33667db376ccd99e8ca0016667
noncomputable def c1908trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3765171336807) c1908trrl c1908trrr
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736777403227) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694203615726) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16ce679002d6cce799e6710011388c0018000), (unpackWindows 18 3 5 0x14eded9ba336766c07da9d4db294650eca314e76d8cdb1d46328c01d876280038000), c1908t⟩
theorem c1908tlll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlll.values = true := by
  decide +kernel
theorem c1908tllr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tllr.values = true := by
  decide +kernel
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766098279601) c1908tlll c1908tllr (by decide +kernel) c1908tlll_closed c1908tllr_closed
theorem c1908tlrl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlrl.values = true := by
  decide +kernel
theorem c1908tlrr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlrr.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011762761170) c1908tlrl c1908tlrr (by decide +kernel) c1908tlrl_closed c1908tlrr_closed
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33688743089) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trll.values = true := by
  decide +kernel
theorem c1908trlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trlr.values = true := by
  decide +kernel
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079647406883) c1908trll c1908trlr (by decide +kernel) c1908trll_closed c1908trlr_closed
theorem c1908trrl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trrl.values = true := by
  decide +kernel
theorem c1908trrr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trrr.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3765171336807) c1908trrl c1908trrr (by decide +kernel) c1908trrl_closed c1908trrr_closed
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736777403227) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694203615726) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 5631047217
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cf310fcc4ff310c0c4f031000c00031300c40f31
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3f80cfe0f3f803f20c3c80cf20f3c800fe
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff0f0c000f3003f03c33000fc00300f0cc3c3
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c33c0ccf0f33cff0f03c3ccf0f0fc3c00cf
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 5637447217
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c003003b00e300cff20fcb3f200c803003c70f1c0cbff2
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 5653471217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c30cf3003b0003cc00cc03200fc800f1000c0303000334000e
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 5653479217
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c000f3003c30030000f0003cc00c000e300c803f20033400300c0c000f1000c8c00e
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 5653495217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33038c30e00fc8cc3230cc8c00e0033400f1033c43c30000c0303000cc0c032
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3303f3cc33003cc30fcc30f3303c030f3c03cc00f0c03c0c0f0cc3
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 5653511217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e33038cc3200cc803f2003c400cd000c03030030c0c032
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c30c33003ccc0fcf00f0303c000f3003c300f3303
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 5653519217
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0e33038cc3200fc8c00e00334c032000c03030003c40c32
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f33033003ccc0f00c0f0303cc00f0c03cf00c3303
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 5653583217
noncomputable def c1916tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3da59db100000194e080006e4328100012cc4a040005a5989d000fbb4b2c00765ad2cb8000000006000006772180000e0b4b2c00000003281
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec75ad69763b1dbb5a5d80766774eaa01d8005a5d8ec702d69763b1c0b53aa8ec75ad4eaa00019894e080004b3b91e01d80023aa8ec76ed4eaa
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75912066) c1916tll c1916tlr
noncomputable def c1916trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18e502d6a4b63956b5a92cece8000b2301d96965d1d8e50016a4b000e000d85c003ee436173b14000100c076000050f01d99dc943c003cb31617
noncomputable def c1916trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec75ad25673b1dbb4959d8eee776b533b3b2ceed4cec702d256763ba0b5ad4d8eedad6b5363959dda92cec54b3ba4b63ba005ad4d8eeeed6b53
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1710855383627) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31783872886) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x12ceed2ce776ddad6b5816b0016cee5bb4ad6902d29663b90c0018000), (unpackWindows 4 3 5 0x3b1c03b00038000), c1916t⟩
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tll.values = true := by
  decide +kernel
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlr.values = true := by
  decide +kernel
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75912066) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trl.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trr.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1710855383627) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31783872886) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 5653591217
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cc00ec000f3003003f4c032000c03030003c403f2
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 5653599217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e33038cc3203cc803f2003c400fd000c03030030c0c032
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f0c33c03c30cf0cc00fcf00f0f03c000f3003c300f3f03
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 5656695217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0e0cc3803f20ccc80cf2300380c0d300c80331000c03031003c4cc32
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c30cf3c30cc00f3303f0303ccc0f0c03c000f3003cf00cc0c3
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 5669471217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334032c0cb0f100c0c3003c40cd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333f03e3fcbff200f8003
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 5669495217
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc03330000c3303000cc03f30
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c03230cc8c3cd033c4c0cd03334cfcd
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c030f30c3c330f0003300f8c33e33cfb3003
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33cc00fccf0f0fc3cff0cc30f
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 5669551217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f233f7cfd00cb0f103f7c3000c0c3003c70fd
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c003300f00fc0f8c3e3fcbff200fbc3e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 5669575217
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ff65ebbea93fd97aefaa55f65ebbea900017aee27400000032810001b88ca040765ebbea93b260002f83ec502f5db853940bd76e000382f5db00000000060000057711803b140bd76e14e98000be0
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72bf5df7ec8fffd77dfb201ff5df7ec9ca70008faa000f5df7ec98afd77dfb201d80023ea8000006538200011194e098a70017acd729d7aefaa40760017acd729c005eb358a70008faa
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694195498665) c1923tll c1923tlr
noncomputable def c1923trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14ef8000c23000fb88d85cecf8000c2301d95dc543d4e5000040301d8000143c0038003617729c00627f807600189fe629c00627fbec5577dfbaffff5df7ec8ec5577dfba53955df7ee8ec50000403
noncomputable def c1923trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x57ff7aed9dffffdebb67772bf7aed9dc07fdebb67762bf7aed9dcfffdebb677ffd80bd55bcff602f556f57d80bd55bd8a7000055ffb14005dd5d4e50017757729c000157d8a702f556f
noncomputable def c1923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015053793095) c1923trl c1923trr
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1511786012594) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17aec00b82f5aee3b88c0018000), (unpackWindows 17 3 5 0x7fff57fe7ffdcafb15f01fee5398a77fec57d87fb007629cafb1476280038000), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694195498665) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923trl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trl.values = true := by
  decide +kernel
theorem c1923trr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trr.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015053793095) c1923trl c1923trr (by decide +kernel) c1923trl_closed c1923trr_closed
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1511786012594) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 5669591217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4032c0cb0f100c0c3003c40fd
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333f03e3fcbff200f8003
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 5685479217
noncomputable def c1925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55199dcf2a000802d3ca801d99dcf2a154602d3ca800000000600000677318001d80b4f2a15d602d3ca8
noncomputable def c1925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb9e76c58aa5a79db162bb69e76c40005a7981d000e0b4f2c000000032810001b98ca04003da79db1
noncomputable def c1925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500662676648) c1925tlll c1925tllr
noncomputable def c1925tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b14005bb480004f3b99e01d80023aa80004c6538262bbb9e76c40005a797c100000194e080004f2f382
noncomputable def c1925tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb14005a7d8ec500169f6a314005a7da8c54f3bed2eb14005bb481050016ed23b153cefb4bac54f3bed2
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801660948178) c1925tlrl c1925tlrr
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1925tll c1925tlr
noncomputable def c1925trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000d85c076000050f01d99dcd43fac54f3b9f601d8005a7d8ec54f3b9f6a3153cee7d8ec50000403
noncomputable def c1925trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b153cee93fac50016a4f0414005a93cec50016a4f3b3a0002c8c003da7963f000fb9e58fe8c50016a4f
noncomputable def c1925trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055274519) c1925trll c1925trlr
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62bbb9e59bd8aeda7966f62a9b9e59bd5d6677356701d99dcd59d546677356762a969e59bd5d602d356701d80b4d59d54602d356762ba0002d6fac54f3ba4f62a80002d6e0aa0000b5b82ba0002d6c00802d3567
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801743936079) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061746678) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4f3bdcf369e400b677305a7b98c0018000), (unpackWindows 12 3 5 0x62bac5500082bac551803b0105758aa31476280038000), c1925t⟩
theorem c1925tlll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlll.values = true := by
  decide +kernel
theorem c1925tllr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tllr.values = true := by
  decide +kernel
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500662676648) c1925tlll c1925tllr (by decide +kernel) c1925tlll_closed c1925tllr_closed
theorem c1925tlrl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlrl.values = true := by
  decide +kernel
theorem c1925tlrr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlrr.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801660948178) c1925tlrl c1925tlrr (by decide +kernel) c1925tlrl_closed c1925tlrr_closed
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trll.values = true := by
  decide +kernel
theorem c1925trlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trlr.values = true := by
  decide +kernel
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055274519) c1925trll c1925trlr (by decide +kernel) c1925trll_closed c1925trlr_closed
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801743936079) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061746678) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 5685495217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc803cd300c8cf320f3c000f1000c00f300c3c00cf1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03c333cfb0003cc00f33c3
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 5685511217
noncomputable def c1927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d99dcf2a007666d3ca855199b4f2a15d666d3ca801d80b4f2a154602d3ca80000000060000065d318000019dcc6015d602d3ca8
noncomputable def c1927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb9e76c4003da79db162a969e76c58aeda79db10000e98ca040006e6328157599dcf2a000382d3cb00000000ca040005a7981d
noncomputable def c1927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462007970984) c1927tlll c1927tllr
noncomputable def c1927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb14005bb480760008eaa3b14005bb4a8c50016ed200013cc0e080004f2e99e62bbb9e76c4000006538200013194e080004f3b99e
noncomputable def c1927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7600169f63b14005a7da8c500169f6eb14005a7da8c54f3bed2a3153cdbb4bac54f36ed23b153cefb4bac54f3bed2
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015037521618) c1927tlrl c1927tlrr
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1927tll c1927tlr
noncomputable def c1927trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000d85c076000050f01d9974d43c076677350fa3153cee7dbac54f3b9f6a3153cda7dbac54f369f63b153cee7d8ec50000403
noncomputable def c1927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ac50016a4f000fb9e5d0cec54f2ea4fa314005a93d8aa6e79b3b000fb98d85cece8000b2362a969e6cec003da79743
noncomputable def c1927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000748567) c1927trll c1927trlr
noncomputable def c1927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62bbb9e6d6d8aa5a79b5b62bb69e6d6d8aa6e79b5beb153cee93d8aa0000b5beb153cda93cec54f3ba4fa3153cee93d8ae8000b5b
noncomputable def c1927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18aeee7966f62a969e59bd8aeda7966f62a9b9e59bd546677356757580b4d59d54666d356757599b4d59d5d66773567
noncomputable def c1927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1461902456167) c1927trrl c1927trrr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801743915599) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015037520374) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x279dee79b4f33cd800b6773cda60b4f2e9cf2edcc6e98c0018000), (unpackWindows 10 3 5 0x18aeb1545758aa30076758aa31476280038000), c1927t⟩
theorem c1927tlll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlll.values = true := by
  decide +kernel
theorem c1927tllr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tllr.values = true := by
  decide +kernel
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462007970984) c1927tlll c1927tllr (by decide +kernel) c1927tlll_closed c1927tllr_closed
theorem c1927tlrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrl.values = true := by
  decide +kernel
theorem c1927tlrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrr.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015037521618) c1927tlrl c1927tlrr (by decide +kernel) c1927tlrl_closed c1927tlrr_closed
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trll.values = true := by
  decide +kernel
theorem c1927trlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trlr.values = true := by
  decide +kernel
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000748567) c1927trll c1927trlr (by decide +kernel) c1927trll_closed c1927trlr_closed
theorem c1927trrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrl.values = true := by
  decide +kernel
theorem c1927trrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrr.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1461902456167) c1927trrl c1927trrr (by decide +kernel) c1927trrl_closed c1927trrr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801743915599) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015037520374) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 5685519217
noncomputable def c1928tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d97cc6ea00763a91ba85498ea46ea15b63a91ba801d80a46ea15260291ba8000000006000003a9118000017cc46015b60291ba8
noncomputable def c1928tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18add237cb1000148ddc74003d237cb162a548df2c4000522328156d97cc6ea00038291bb00000000ca040006623281
noncomputable def c1928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453409377192) c1928tlll c1928tllr
noncomputable def c1928tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9314005372800046f989e01d800236a8ec50014dca00011194e080005dc838262a598df2c58ade637cb100000194e080005dd489e
noncomputable def c1928tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c500148eedb151be7728ec500148ee931400523b8ec546f9dca3b15775372a4c55dd4dcadb15775372a4c546f9dca
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763733614026) c1928tlrl c1928tlrr
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1928tll c1928tlr
noncomputable def c1928trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80a4543cec5000040300011bb900c076000050f3b151be63ba4c546f98ee3b1577523ba4c55dd48eedb1577523bb6c546f98ee
noncomputable def c1928trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c50014947000f1bba88cec500149479314005251c003e62361701d97cc543c0038003617000f488d85cecd8000a23
noncomputable def c1928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31736796431) c1928trll c1928trlr
noncomputable def c1928trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc6eea5362a4000294d8ad8000a5362a51bba94e4c546f99479315775251f6c55dd49473b151be651f6c546f9947
noncomputable def c1928trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a548dd99d8add23766762a598dd99d5265f3155f56d80a4557d5263a9155f56d8ea4557d5b65f3155f
noncomputable def c1928trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453312251231) c1928trrl c1928trrr
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015052847431) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675468014) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46f9cc6f48deeea0014be62ea44148c6eecc47488c0018000), (unpackWindows 10 3 5 0x18adb15256d8a9300766d8a931476280038000), c1928t⟩
theorem c1928tlll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlll.values = true := by
  decide +kernel
theorem c1928tllr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tllr.values = true := by
  decide +kernel
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453409377192) c1928tlll c1928tllr (by decide +kernel) c1928tlll_closed c1928tllr_closed
theorem c1928tlrl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlrl.values = true := by
  decide +kernel
theorem c1928tlrr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlrr.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763733614026) c1928tlrl c1928tlrr (by decide +kernel) c1928tlrl_closed c1928tlrr_closed
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trll.values = true := by
  decide +kernel
theorem c1928trlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trlr.values = true := by
  decide +kernel
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31736796431) c1928trll c1928trlr (by decide +kernel) c1928trll_closed c1928trlr_closed
theorem c1928trrl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trrl.values = true := by
  decide +kernel
theorem c1928trrr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trrr.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453312251231) c1928trrl c1928trrr (by decide +kernel) c1928trrl_closed c1928trrr_closed
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015052847431) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675468014) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 5685559217
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cc03ec000f300300ff4c032000c030f0003c403f2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
