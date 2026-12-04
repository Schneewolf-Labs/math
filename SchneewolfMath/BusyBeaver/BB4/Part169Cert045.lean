import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1838M : Machine 4 := unpackMachine4 460741217
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0c8c0ef03833d3cf4cf100c00f1f3c7f3d
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 8140749217
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc3303b3f23fc8f0ec3cb032ccc80f100c03300cf4cf2
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 20940749217
noncomputable def c1840tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03ff0cffc0cff0000c00ff0c3fc3cff0
noncomputable def c1840tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7c33100cc7033130cc400f1
noncomputable def c1840tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1840tlll c1840tllr
noncomputable def c1840tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf4033dc0cf4fff1f3fc43ff1cffc7fff1
noncomputable def c1840tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff73ffd3fff7cffd03ff70ffd33ff43ffd
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1840tlrl c1840tlrr
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1840tll c1840tlr
noncomputable def c1840trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338300e00338000e300c830f2cc3cb000e
noncomputable def c1840trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38c3cef033803cec0f3bc3ce
noncomputable def c1840trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1840trll c1840trlr
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30c3c030c30c300fffffcecff38ffcef3f380fcec3f38cfce0ff3800c3
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1840t⟩
theorem c1840tlll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlll.values = true := by
  decide +kernel
theorem c1840tllr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tllr.values = true := by
  decide +kernel
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1840tlll c1840tllr (by decide +kernel) c1840tlll_closed c1840tllr_closed
theorem c1840tlrl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlrl.values = true := by
  decide +kernel
theorem c1840tlrr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlrr.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1840tlrl c1840tlrr (by decide +kernel) c1840tlrl_closed c1840tlrr_closed
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trll.values = true := by
  decide +kernel
theorem c1840trlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trlr.values = true := by
  decide +kernel
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1840trll c1840trlr (by decide +kernel) c1840trll_closed c1840trlr_closed
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 460757217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc30cf403003c7032
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 3020773217
noncomputable def c1842tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x721c03c76c2a8700f1db0755003c76c2b5400f1db02a1c03c76c10e400f1db02d5003c76c0000476b180000000006000001ecb180015003c76c115400f1db0
noncomputable def c1842tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a78eea84a8a9e3baa12a1c78eea85c871e3baa1aa1c78eea84000663b595000a7cdaa840006d632810000000ca040005963281000003d96540029e3baa1
noncomputable def c1842tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703798704) c1842tlll c1842tllr
noncomputable def c1842tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755003daae6b5400f6ab9439003daae4b5400f6ab9455003daae5d5a9e3baa1ad6a78eea84b5a9e3baa1aa2a78eea850ea9e3baa1456a78eea8405400f6ab9
noncomputable def c1842tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c8600078e5aa18001e395c8700f6ac9aa1c03dab24a8600078e5755078eeae6b541e3bab9439078eeae4b541e3bab9455078eeae4a8700f6ac9
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22580279993) c1842tlrl c1842tlrr
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961355360929) c1842tll c1842tlr
noncomputable def c1842trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15198edcb8b540007746aa1c00024790e9000091e015003d9cb8002800040e000a7b2d0390e90000382015803e6394054000038274a40000e08002c76b40e
noncomputable def c1842trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c870007966016a03c51baa8a8007cda43aa001f36805a80f9cda2a1c001f368a8a8007cda7550001dd1ab540007746439003e5d19c8a8007cda
noncomputable def c1842trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190779713350) c1842trll c1842trlr
noncomputable def c1842trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ed2dc870007b4b2a1c7cc51b80028007b23015003e6ced15a80f146e756a03c51b90ea80f146e722a03c51baa8a80f146e2d6a03c51bab5a80f146e
noncomputable def c1842trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8700f9657000a7ce595eb5400f96572a1c03e595dc8700f96572d5003e595d15400f965743a4001ed2c05400f9657439003e595dd5400f9657
noncomputable def c1842trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922456841035) c1842trrl c1842trrr
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724374066286) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1161251813605) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663b01f203d8f9880f18ed67b2c0038000), (unpackWindows 21 3 5 0x56b5756a8ad4b5aa1d5aa2ae454a8a80b543a55439c87150ead50eaa115416a8439002a00028000), c1842t⟩
theorem c1842tlll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlll.values = true := by
  decide +kernel
theorem c1842tllr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tllr.values = true := by
  decide +kernel
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703798704) c1842tlll c1842tllr (by decide +kernel) c1842tlll_closed c1842tllr_closed
theorem c1842tlrl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlrl.values = true := by
  decide +kernel
theorem c1842tlrr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlrr.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22580279993) c1842tlrl c1842tlrr (by decide +kernel) c1842tlrl_closed c1842tlrr_closed
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961355360929) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trll.values = true := by
  decide +kernel
theorem c1842trlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trlr.values = true := by
  decide +kernel
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190779713350) c1842trll c1842trlr (by decide +kernel) c1842trll_closed c1842trlr_closed
theorem c1842trrl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trrl.values = true := by
  decide +kernel
theorem c1842trrr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trrr.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922456841035) c1842trrl c1842trrr (by decide +kernel) c1842trrl_closed c1842trrr_closed
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724374066286) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1161251813605) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 4300773217
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x641803d2704ac800f49c12b1803d27058c600f49c1831803d270400000f4595000a7bd26840000003281000000006000001e8b1800001458ca0405600f49c1
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ef48ac98007bd283200002079908000081e015003d1cb8002800040e000a7a2d0399080000382832003d2704054000038284200000e098c8000081e
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702955534785) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15003de8ecac80007a432b20001e17805600f785e000a001e88d8c6000785e8318001e17805980f7bd28326001ef499098007bd22b18001e179906000785e
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20c800f764f000a7bdd93d90600f764f2b2003dd93d8c800f764f2b1803dd93d8c600f764f8320001e90d9080007a43015803dd93e0c600f764f
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702954564163) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703357217746) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf701e87a2c0038000), (unpackWindows 12 3 5 0x642106418c81590641906318c6158c015802a00028000), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702955534785) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702954564163) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703357217746) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 5580773217
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x939c00237240029f36aa9739c002372400059a3281000000006000001ecd1800000000ca0400000f6695
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15403da0da4ed8000ca294b600032880029ecd50e74a400237240550000382000a0001439ced8000ca2
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553089658313) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7ce5d5c0028007b2b015403e6d0e5290000403016a03e7369ce9000040393a4000100dd29000091f
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74a40065dbe4e7001976f949c0065dbc05700f9967939c000259e52700009672ba4001e59dce7001976f
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153941351) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291955930) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf901ec7b340038000), (unpackWindows 9 3 5 0x3a522ba5293a4e739ce015c02a80028000), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553089658313) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153941351) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291955930) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 9420773217
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f2c33c8fcf2c03cb0032300c8f0f200cf400f100fc43331000c00cf00fcc40f3d
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf30f0cc0c30c30ccfc30c338c30e33c38c00ec3fc8fff20c0383cce
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 10700773217
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c800f100fc4033d0ccc40f31000c00cf000cc43f31
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8fcf200fcb03f23c3cb0cf203ccb00f20c3c83cf2
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1846tll c1846tlr
noncomputable def c1846trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc338c30e03c38cf0e3ffc8c00e03fcb0ff20ffc8300e
noncomputable def c1846trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03cf0cf3c0fcf30f0c0fc33030c30c30330ccfc3
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trl.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trr.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 11980773217
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8303200fc4033dc00c833310fcc40031000c00cf0030c400f1
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c8fcf20fccb00f23c3c83332c3ccb0332330c83c3230cc8cf32
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3380c0330c38cf0e0c338300e33038fff23cfcb0ff2300383c0e
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0f0f0033c0ccf0f30cc3c33030c30c33330ccfc3
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 17100773217
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c1a03d2704ad800f49c12b5a03d2705ad680f49c1835a03d270400000f4595000a7bd26840000003281000000006000001e8b1800001458ca0405680f49c1
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ef48ad98007bd283600002079b08000081e015003d1cb8002800040e000a7a2d039b080000382836003d2704054000038284200000e09ad8000081e
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844689455553) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15003de8ecad80007a432b60001e17805680f785e000a001e88dad6800785e835a001e17805980f7bd28366001ef49b098007bd22b5a001e179b06800785e
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d800f76cf000a7bddb3db0680f76cf2b6003ddb3dad800f76cf2b5a03ddb3dad680f76cf8360001e90db080007a43015a03ddb3e0d680f76cf
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844688484931) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845091138514) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf701e87a2c0038000), (unpackWindows 12 3 5 0x6c2106c1ad815b06c1b06b5ad695ad015a02a00028000), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844689455553) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844688484931) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845091138514) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 22220773217
noncomputable def c1849tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43b003d2705d8800f49c19e2003d270673c1eed9c143b07bb6705d3c1eed9c1c4f07bb670400000f45950001458ca040005eed5950000000ca040000000180000176ac6000001e8b1800000d58ca040029ef49a1
noncomputable def c1849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29e8b40e000a0001038002ddab40e84200000e0a7899eed9e101500000e0b1080000382c4e67bb6785d399eed9e19ce67bb6784a871eed9e19cf003d270713c00f49c143a67bb6785d899eed9e1
noncomputable def c1849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008971954625) c1849tll c1849tlr
noncomputable def c1849trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7620001e17a7898007bd2016603def4b1098007bd22a1c7bdf0d8a870007bd27626001ef49d8980f7c369ce603df0db13980f7c3643a603df0da788000081e01517bb5cb805400f472e74e603df0da78980f7c36
noncomputable def c1849trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ef76cf9cf003ddb3f13c00f76cf43b003ddb3dd8800f76cf9e2003ddb3dd3c00f76cf7620001e90c05400f7a3bc420001e90d0ec00f785e9cf0001e17b13c000785e000a001e88e7880007a43
noncomputable def c1849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008970983518) c1849trl c1849trr
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3369401845790) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3dee03dc07a5eed3d1776ac0038000), (unpackWindows 17 3 5 0x62789cf0e9e10ec4f13762789ce739ba7343a73c41d8862102a1c02a00028000), c1849t⟩
theorem c1849tll_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tll.values = true := by
  decide +kernel
theorem c1849tlr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tlr.values = true := by
  decide +kernel
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008971954625) c1849tll c1849tlr (by decide +kernel) c1849tll_closed c1849tlr_closed
theorem c1849trl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trl.values = true := by
  decide +kernel
theorem c1849trr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trr.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008970983518) c1849trl c1849trr (by decide +kernel) c1849trl_closed c1849trr_closed
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3369401845790) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 23500773217
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00c800f100fc4033d0ccc40f31000c00cf000cc43f31
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f203fc83cf23f3c833f23c3c80cf2003cb00f20c3cb0cf2
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00f3800ce0c3380cce0c038030e3ffc8000e30038c30e
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff00f0cc3c30030cc0c30c30c0fc3
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 24780773217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2c33c8fcf2c03cb0032300c8f0f200fc43f31003c43331000c00cf003cc4033d
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff03f0c30c330f0c33ff0f338c30e0c338c00e0ffc8fff20c038c0c3
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 460781217
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c00f10cf70f2
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 8140789217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0cb33203c80f100c03300cc433d
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c33f0cf0ecfc8ff23038cc3
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 20940789217
noncomputable def c1854tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a5bdbeb20aae1f6fac8bab87dbeb239291f6fac8000000006000001f6f18094a47dbeb215c91f6fac8
noncomputable def c1854tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd47dbebc15751f6faf095d47dbebc00551f6faf05725bdbeb20aae6f6fac8bab9bdbeb20b751f6faf0
noncomputable def c1854tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3928132877000) c1854tllll c1854tlllr
noncomputable def c1854tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaafb7d6ea405bedf5ba92aafb7d6ea400000f86950000000ca040006de32810000d3a0a04002edf5ba9
noncomputable def c1854tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a5b7d6f2797bedf5ba9572fb7d6ea657bedf5ba9e4afb7d6ea4b7bedf5ba955efb7d6ea6f7bedf5ba9
noncomputable def c1854tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2554412882857) c1854tllrl c1854tllrr
noncomputable def c1854tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948450085616) c1854tlll c1854tllr
noncomputable def c1854tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab803e2f255c900f8bc92ab803e2f2652900f8bc95725b7d6f24aae6df5bc9bab9b7d6f2792900f8bc9
noncomputable def c1854tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d5b7d6fc65756df5bf1bdd5b7d6fc4b756df5bf1e4a47de2f255c91f78bc90155b7d6fc55756df5bf1
noncomputable def c1854tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553659493321) c1854tlrll c1854tlrlr
noncomputable def c1854tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55d403ef8f805500fbe3e2dd403ef8fa52900f883657247c36478002e1a7da2e4a403e20d95c9000091e000bbdbd43b929000091e000a000143a5290000382e4a40000e080001f0d382000a7dbd43b9291f0d91e
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1854tlrl c1854tlrr
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3928131328969) c1854tll c1854tlr
noncomputable def c1854trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d4d3ef8fa57534fbe3ebdd4d3ef8f8b7534fbe3ebdd403ef8fb97500fbe3e0154d3ef8f957534fbe3e
noncomputable def c1854trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaae7dbd55805b9f6f5562aae7dbd55af751f7be3e2dd47def8f95751f7be3e95d47def8fb9751f7be3e
noncomputable def c1854trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22850027070) c1854trlll c1854trllr
noncomputable def c1854trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16fbdbd55b97b9f6f556572e7dbd55a57b9f6f556e4ae7dbd558b7b9f6f55655ee7dbd55af7b9f6f556
noncomputable def c1854trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5efbdbd55a57bef6f556bdefbdbd558b7bef6f556baafbdbd55a52bef6f556e4afbdbd55957bef6f556
noncomputable def c1854trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733348296022) c1854trlrl c1854trlrr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2554330543446) c1854trll c1854trlr
noncomputable def c1854trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4aed3ef78b92b80fbde294aed3ef7895cb8007de294a0001f78a52b8007de2e4ae001f78a52b80fbde2
noncomputable def c1854trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab8d3ee5b8aae00fb96ebab803ee5b8aae61a796e2ab8001e5baeae000796e5725869e5baeae61a796e
noncomputable def c1854trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497064569198) c1854trrll c1854trrlr
noncomputable def c1854trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x57247dedf7e5291f7b7dfe4a47dedf7caae00fb7dfe4a403edf7d5c900fb7dfbab803edf7d5c90007c4b94a4001f12f9290007c4b94a403ef10c00061a74030000d3ede5c0028007c2be4a403ef10e52900fb7df
noncomputable def c1854trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207859255662) c1854trrl c1854trrr
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497852474710) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574028619326) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xfbdb4fb01f603e37b79f6f3e1b869c0038000), (unpackWindows 24 3 5 0xbab855715cbf2f7bdef2bdd57b96f7e4af295eeab9557016eae4b9294a52e5d57baa5752aea2dd402a80028000), c1854t⟩
theorem c1854tllll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllll.values = true := by
  decide +kernel
theorem c1854tlllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlllr.values = true := by
  decide +kernel
theorem c1854tlll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3928132877000) c1854tllll c1854tlllr (by decide +kernel) c1854tllll_closed c1854tlllr_closed
theorem c1854tllrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllrl.values = true := by
  decide +kernel
theorem c1854tllrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllrr.values = true := by
  decide +kernel
theorem c1854tllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2554412882857) c1854tllrl c1854tllrr (by decide +kernel) c1854tllrl_closed c1854tllrr_closed
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948450085616) c1854tlll c1854tllr (by decide +kernel) c1854tlll_closed c1854tllr_closed
theorem c1854tlrll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrll.values = true := by
  decide +kernel
theorem c1854tlrlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrlr.values = true := by
  decide +kernel
theorem c1854tlrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553659493321) c1854tlrll c1854tlrlr (by decide +kernel) c1854tlrll_closed c1854tlrlr_closed
theorem c1854tlrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrr.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1854tlrl c1854tlrr (by decide +kernel) c1854tlrl_closed c1854tlrr_closed
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3928131328969) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trlll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlll.values = true := by
  decide +kernel
theorem c1854trllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trllr.values = true := by
  decide +kernel
theorem c1854trll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22850027070) c1854trlll c1854trllr (by decide +kernel) c1854trlll_closed c1854trllr_closed
theorem c1854trlrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlrl.values = true := by
  decide +kernel
theorem c1854trlrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlrr.values = true := by
  decide +kernel
theorem c1854trlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733348296022) c1854trlrl c1854trlrr (by decide +kernel) c1854trlrl_closed c1854trlrr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2554330543446) c1854trll c1854trlr (by decide +kernel) c1854trll_closed c1854trlr_closed
theorem c1854trrll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrll.values = true := by
  decide +kernel
theorem c1854trrlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrlr.values = true := by
  decide +kernel
theorem c1854trrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497064569198) c1854trrll c1854trrlr (by decide +kernel) c1854trrll_closed c1854trrlr_closed
theorem c1854trrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrr.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207859255662) c1854trrl c1854trrr (by decide +kernel) c1854trrl_closed c1854trrr_closed
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497852474710) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574028619326) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 8140797217
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb032ccc80f100c03300cc433d
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cf0ecfc8ff230380c3
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 20940797217
noncomputable def c1856tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb756f6faf055d5bdbebc15751f6faf0bdd47dbebc00556f6faf0bab87dbeb200551f6faf000000000600000376f1802ab87dbeb20b751f6faf0
noncomputable def c1856tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x157bedf5ba9bdefb7d6ea4aabedf5ba9baafb7d6ea4b7bedf5ba9000003e1a54002edf5ba90000000ca040006de3281000186a0a0405bedf5ba9
noncomputable def c1856tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261339204336) c1856tlll c1856tllr
noncomputable def c1856tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25290000382e4a40000e095756df5bf1bdd5b7d6fc40550000382bab87de2f240556df5bf12ab803e2f26eae00f8bc92ab87de2f24b756df5bf1
noncomputable def c1856tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x157500fbe3ebdd403ef8f95c900f8836015403ef8f8b7500fbe3ee4a400024795c9000091e000a7dbd438002b76f50e000bbdbd4380029f0dda2
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1856tlrl c1856tlrr
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497065556937) c1856tll c1856tlr
noncomputable def c1856trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eab9f6f5562dee7dbd55af751f7be3e016e7dbd558aab9f6f55601547def8f8b751f7be3e2dd586ef8f957561bbe3ebdd586ef8f95751f7be3e
noncomputable def c1856trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eabef6f5562defbdbd55af7bb76f556016fbdbd558aabef6f556baaeddbd558b7bb76f556bdee7dbd55805bb76f5562aaeddbd55957bb76f556
noncomputable def c1856trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476293752150) c1856trll c1856trlr
noncomputable def c1856trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eae1f0d96e2ab803ee5b8aae000796ebab8001e5b8aae1f0d96e572e001f7895cb80fbde2bdefbdbd55b9280007de2e4ae001f7895c9000796e
noncomputable def c1856trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaae1f7b7dfbab87dedf7d5c900fb7df2ab803edf7eeae00fb7df572403ef10f9290007c4b00007c3500c00061bb797000a001f0ad5c90007c4b
noncomputable def c1856trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804729710) c1856trrl c1856trrr
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476377638230) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22919495230) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xfbde1bb01f603e37b7b76f3ede7c340038000), (unpackWindows 16 3 5 0xbab85572f7baaf72def755caab80b75725c94af752aea2dd402a80028000), c1856t⟩
theorem c1856tlll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlll.values = true := by
  decide +kernel
theorem c1856tllr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tllr.values = true := by
  decide +kernel
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261339204336) c1856tlll c1856tllr (by decide +kernel) c1856tlll_closed c1856tllr_closed
theorem c1856tlrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrl.values = true := by
  decide +kernel
theorem c1856tlrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrr.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1856tlrl c1856tlrr (by decide +kernel) c1856tlrl_closed c1856tlrr_closed
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497065556937) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trll.values = true := by
  decide +kernel
theorem c1856trlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trlr.values = true := by
  decide +kernel
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476293752150) c1856trll c1856trlr (by decide +kernel) c1856trll_closed c1856trlr_closed
theorem c1856trrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrl.values = true := by
  decide +kernel
theorem c1856trrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrr.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804729710) c1856trrl c1856trrr (by decide +kernel) c1856trrl_closed c1856trrr_closed
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476377638230) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22919495230) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 524645217
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cf0e303830e030c3f203cb0f20cc803003c7032cccb3f2
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 3148645217
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x330c30fc0c803003c4c0e
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 8268645217
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30c3cc0e3c38cc3cccb0f200c00f1c0cb3f2
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 9548645217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323cc80f100c00310cc7032
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0c30f033cf0ecfc8ff23038cc3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 14668693217
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc3303b0f2cfc8f0ec0c80f10f34cf000c03303fc3332
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 14668709217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332ccc80f100c0cf03fc03cd
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3033038f0e000c0c3
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
