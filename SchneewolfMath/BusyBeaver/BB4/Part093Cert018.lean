import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1806M : Machine 4 := unpackMachine4 21644640677
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x751c0000e093670000382000075b4804000456d20101120000e0800200eb4b4000938ad2d000000eb69000000000600002000048c000138ada400000003201
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cea4e33746226d38cdd1acea00f3746226c03cdd1a8ea4e33746011279c6cb8044c671b2eb3a80001c7889b000071e0112001ecba8ea00f3746
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811592967966) c1806tll c1806tlr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4480f38da011338ce36936700f38d2751d38ce3493674e338d2751d19c69393674671a4e4d9c001e939d471e71a4e4d9c79c6939d4700f38d2
noncomputable def c1806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cea46719bb226d19c66eecea1e719bb226c79c66ee8ea46719bbb3a8001e6ec89b00079bb000879c569c00246715a7a3a8001e6ee8ea1e719bb
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901031) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011923774030) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9c6603ce3389e719c5603ac0038000), (unpackWindows 8 3 5 0x226d67528ea26ce751c02240020000), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811592967966) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trl.values = true := by
  decide +kernel
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trr.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901031) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011923774030) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 21708640677
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1347000038294a40001c780448000382000075b4804000456d201949c0000e0800200eb4b4000918ad2d000000eb69000000000600002000048c000118ada400000003201
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226803c651a5291e3194694a403c651a92900f19464d2403c651a5290007946a4a4001e5180449e31a2e22680001c780448007a2e011318c68b93490007946
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828504401694) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4a4001e2ec89a00078bb000878c569c00246315a794a4001e2ed3494631946226918c651a52946319464d2478c651889a1e31946a4a518c651800200075a7
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11203c634c044c6318d3a4a518c632d34946318cb226918c632d3491e318cb226878c632e5291e318cba4a403c632d34900f18cba4a478c632e52946318cb
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553627482315) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828536060230) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), (unpackWindows 7 3 5 0x44d1349525294a402240020000), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828504401694) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553627482315) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828536060230) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 20495856677
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0c338c03f00f34000d0033430320030403fc0000403f0000c030f0000f00fc1
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 20495872677
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00f3430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 20495888677
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33040fc103ff00f3c00ff000c10ffc033f003fc030f0000c00f3000fc0003c
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcc0ff300fc00ff30ffc30ce0cf3833f203f3430320ffc83fce
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20495896677
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f003fc303203f0403cd0c33803fc03c0403f0000c030f0000f000c1
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 20495936677
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03dfc3040fc10030403fcfc004f0c1000f0f3f0fcfc030f0000c3c03000fc3c03c
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc0ff0c3383032cc0c8c03f3fff7f3fd0fff403fd0c3f7f0fd3cff7fffd
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 20495944677
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00ff430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 20495952677
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc30ce00ff43032300fc03fc0030403f0000c030f0000f00fc1
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 20495968677
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04003c00ff00ffc0cfc00ff0000c030f000fc03ff0
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00ff303fcc3ff0cf383fce03ff430320c338c03f
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 20495976677
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00ff430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 21212640677
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80c10f04c3203f033c3cf003c00c03f030f03fc
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcfce03cccff3c38c0e0c3bff2f3c8ff20038cce
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 20518240677
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fc00ff033fc3cff0f03c000c003f0000f3f03c
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc3f800ff3c3fc30fe03f043032fc0c8f0fe
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 20521504677
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9272000e12649d8000a1d2272000e1240001daf201927203b5f000000003201227600028764b900ed4bc000803b52f08b900ed4bc4e60000123000000001804e640000600002000048c000003b5e4089c80ed7c0
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e60001da9d7248014cee0008001da9d7248007db692e4d7d96980448007db6011200533b800235f65a601120000e0b3048000382011276bed9649c8000951011676be5657259daf9595c9276bed948b935f65a6
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591765965137) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 11 3 5 0x124e489cc97222e49cc1725808b5c9202240020000), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591765965137) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 20521512677
noncomputable def c1820tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0fc00cf0f33c0fcf0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c1820tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc033f3c33cf3cf000fcf00f00c3cf3fc0fff0000f3cc3c
noncomputable def c1820tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1820tlll c1820tllr
noncomputable def c1820tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c13f304f3013fc0400c1f3ff0f00100ff3c3fc03ff0fc01
noncomputable def c1820tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf34ff0d3c334fccd3c034fc0d3cf040fc13ff04f30d
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1820tlrl c1820tlrr
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c1820tll c1820tlr
noncomputable def c1820trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f32cfccb3c320cccb33320c0cb30320ff373fcd3ff343c32
noncomputable def c1820trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ecfcfb3c3e0ccfb333e0c0fb303ecf3cb33f2cffc83c3e
noncomputable def c1820trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1820trll c1820trlr
noncomputable def c1820trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fcf0ff3ffe0c0ff303f0cffb33fecc3f83cfecf3f83ffe
noncomputable def c1820trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3fffc0ff033ffccff0fcff3f3fcccfc0f3ff3cfc00ff
noncomputable def c1820trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c1820trrl c1820trrr
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1820t⟩
theorem c1820tlll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlll.values = true := by
  decide +kernel
theorem c1820tllr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tllr.values = true := by
  decide +kernel
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1820tlll c1820tllr (by decide +kernel) c1820tlll_closed c1820tllr_closed
theorem c1820tlrl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlrl.values = true := by
  decide +kernel
theorem c1820tlrr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlrr.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1820tlrl c1820tlrr (by decide +kernel) c1820tlrl_closed c1820tlrr_closed
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trll.values = true := by
  decide +kernel
theorem c1820trlr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trlr.values = true := by
  decide +kernel
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1820trll c1820trlr (by decide +kernel) c1820trll_closed c1820trlr_closed
theorem c1820trrl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trrl.values = true := by
  decide +kernel
theorem c1820trrr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trrr.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c1820trrl c1820trrr (by decide +kernel) c1820trrl_closed c1820trrr_closed
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 20521584677
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03d0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20521592677
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3fcf03d0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 20524640677
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc03043c103f03fc00c03f000f0ffc
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33ffcfe30fbc3e33f8ffe
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 20655840677
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000400c1c0ff330fc00ff3c3fcc00f3c3f0000f003f0000c30030c0fc030fc
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00fffc00c30fecc3f8f03f0c0c8ffc1fff070fc1f03040fc1f3f04f03e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 20783840677
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f070fc10030703fcf0ff300c1cc3f0003c0c3f303f0000c003f0f0fc003fc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fff003c000fc0033c0fc30fecc3f830323ff07ffc13c0f80003
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 20911840677
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f003c00c03f030f0cfc
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc0fff00fc3f33ffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 21103840677
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcc3ff0fc0ff3ffbffef0f8cfef3fbc03
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 21359840677
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc0ff33fcffefff8cfe30fbc3ef3fbc33
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 21743840677
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f03fccff3ffbffef0f8cfef3fbc33
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 21244640677
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffc03043c103f0cfc00c03f000f03fc
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffefff83f333fbcfe30fbc3e03f83fe
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21766240677
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0e03fcfc10f073c130cb0c1c3f00c1c0f0030c0c003c03f0cc1
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 21769440677
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cb3c13f04c0ec30700103040fc00c003cc3f03c1
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 21836640677
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fcc323f0703230383c103070c103f003000f303cc3f33c1
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 22028640677
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133040fc00c003cc0f30fc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc0e3f0703230c8cc3
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 22284640677
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf073fc03070c103f30fc00c003c0cf03fc
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf20ccb33200cb03230c8f32
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce0c3b30e003b00e3038f0e
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3030f0c3330cfc3
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 22348640677
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c3073fc0304cc1c3f333c03f303c00c003c0cf03fc
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00ecfc8cf20fc8ff203cb3323cc8c3200cb0320ccb0f2
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1836tll c1836tlr
noncomputable def c1836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f303c00cfce000cc030f3b0ce3338f0e0c3b30e033b3ce
noncomputable def c1836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff3c33f0ccc3030f0c30f0f03f
noncomputable def c1836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1836trl c1836trr
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836trl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trl.values = true := by
  decide +kernel
theorem c1836trr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trr.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1836trl c1836trr (by decide +kernel) c1836trl_closed c1836trr_closed
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 22924640677
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cff00c1c3070fc00c003c03f03fc
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3f23fc8c323f04032c0c83f2
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1837tll c1837tlr
noncomputable def c1837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3ce3f38cce30380cec3383ce
noncomputable def c1837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff333cc3f3cfcc0ff
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trl.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trr.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 22988640677
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038c320038032cf04fc1c0cb0c1cff00c1c3f003000f00fc0ff03c1
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303ff0f33f380f30f380cec338ccecf38cf3
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21839840677
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3038fc130cb0030f040c1c3040fc00c003cc3f33c1
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 21903840677
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff30cb3c13f04c0ec30400103040fc00c003cc3f03c1
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 21967840677
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070fc00c003c03f00c1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc00330c800e303b003
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 22031840677
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3038fc130c80030f040c1c3040fc00c003cc3f33c1
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 22223840677
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fcc320f073c13f04c0e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 22287840677
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c0ec00c0c100c003c03f03c1
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 22351840677
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcc0ec00cc0303043c100c003c03f0c32
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 22543840677
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcc320f073c13f04c0e
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22607840677
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3038fc130cb0330f040c1c3040fc00c003cc3f33c1
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 22671840677
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033ff04c323038c33
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 22863840677
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcc32cf04fc13038cc103070c103f003000f303cc3f03c1
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 22927840677
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c133070fc0ff303c00c003c03f33fc
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3338fce30c8cf2303b033
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 22991840677
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c133070fc0ff303c00c003c03f33fc
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3b03330c8c0e3338cf3
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21798312677
noncomputable def c1852tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2358806faac001875beab0006006faac6562001eab23588007aac656201beab1958800048c8d6200012323588000180000000006019588000180000800012300060007aac
noncomputable def c1852tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1875caab19589d72aac001801caab19588072aac8d6201caab0006496faac656325beab1958bd6faac8d6275beab00063d6faac8d62f5beab2358c96faac
noncomputable def c1852tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741774322348) c1852tlll c1852tllr
noncomputable def c1852tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e4b631032a000e5140002deb631000003ad8440000deb6310000392d8c5958c972aac8d6325caab2358bd72aac0018f5caab1958bd72aac001925caab00000003201
noncomputable def c1852tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1120000e0ab148000382ac6a392e5140caae4b945ac6ab92e5140caadeb945ac6ab7ae5140ca8deb945032a03ae516b1a80eb945ac6a37ae5140ca8e4b945
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051053893) c1852tlrl c1852tlrr
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428969101996) c1852tll c1852tlr
noncomputable def c1852trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcaae4b8beac6ab92e2f80ca8e4b8be032ab7ae2fab1aadeb8beac6a392e2fab1a80eb8be032a37ae2fab1a80038beac6a00022780ca80038be032a03ae2fab1a8deb8be
noncomputable def c1852trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac6ab92df2800200075a7032a392df2ab1a8e4b7ca032ab92df2ab1a8deb7ca032ab7adf2ab1a80eb7caac6a000df280ca80eb7ca032a37adf2ab1aadeb7ca
noncomputable def c1852trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54358194122) c1852trll c1852trlr
noncomputable def c1852trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1925bd75d958c96f5d70018f5bd75d958bd6f5d78d62f5bd75c0061d6f5d7656275bd75d958806f5d78d62001d69c006006f5d78d6201bd75e3589d6f5d7
noncomputable def c1852trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x656325c975e358c9725d76562f5c975e358bd725d7001925c975d9589d725d78d6275c975e35880725d7001801c975d95880725d7001875c975c0063d725d7
noncomputable def c1852trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429015225815) c1852trrl c1852trrr
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741743486375) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54358182046) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x92e4f5c8eb9007292def5bceb7806f5c96392d6f58deb01d6001c0018000), (unpackWindows 7 3 5 0x158d40cac6b1656200300020000), c1852t⟩
theorem c1852tlll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlll.values = true := by
  decide +kernel
theorem c1852tllr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tllr.values = true := by
  decide +kernel
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741774322348) c1852tlll c1852tllr (by decide +kernel) c1852tlll_closed c1852tllr_closed
theorem c1852tlrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrl.values = true := by
  decide +kernel
theorem c1852tlrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrr.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051053893) c1852tlrl c1852tlrr (by decide +kernel) c1852tlrl_closed c1852tlrr_closed
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428969101996) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trll.values = true := by
  decide +kernel
theorem c1852trlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trlr.values = true := by
  decide +kernel
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54358194122) c1852trll c1852trlr (by decide +kernel) c1852trll_closed c1852trlr_closed
theorem c1852trrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrl.values = true := by
  decide +kernel
theorem c1852trrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrr.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429015225815) c1852trrl c1852trrr (by decide +kernel) c1852trrl_closed c1852trrr_closed
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741743486375) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54358182046) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21798384677
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07cfc03040fc00c3c3000f0cfc
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbc3ef3f4c3230f83fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21798392677
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f578073aac001875ceab00060073aac655e001eab1f578007aac655e01ceab1957800048c7d5e0001231f588000180000000006019588000180000800012300060007aac
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afa8e6b9bd032ab9ae6f6afa80eb9bd0000b9ad8c40ca80eb9bd032a39ae6f40000003201000003ad845957cd73aac7d5e75ceab00064d73aac7d5f35ceab00000e6b631
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741505903276) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afa8e6b7ce032ab9adf3aafa80eb7ceabea000df380ca80eb7ce032a39adf380ca800089eabea00022780448000382032a000e716afa80039c5abd20000e080ca80037ce
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x655f35cd75df57cd735d7655e75cd75df579d735d7001935cd75d95780735d77d5e01cd75df5780075a70008001d69d95780075a7001801cd75c0061d735d7
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509779406) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509779901) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d733ae601cd7358e6b01d6001c0018000), (unpackWindows 7 3 5 0x157d40cabeaf655e00300020000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741505903276) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509779406) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509779901) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 21801440677
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30c8c3e03fcfc1f3043c1cf07fc1
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 21871840677
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc0303fffc10f073c13f04c32
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 21935840677
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc0303fcc323f07fc130f83c103070c1c3f003000f00fcc0073c1
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 21999840677
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c3f00c100c003c03f30c1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fcc0330cb03e30fbc03
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 22063840677
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303fc003ff04c3230fb003
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 22319840677
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3ef00c0c100c003c03f03c1
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 22575840677
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc3303fffc10f073c13f04c32
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 22703840677
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3ef0cc0c100c003c03f03c1
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 22831840677
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0ff30c8c3ef0fbcfc03040fc00c003c33f03c1
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 22524640677
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3233f03fc00c003c03f0ffc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ffbffe0fcfcfef0f80fe33f83fe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 23171056677
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc3cd30c83f2030400d00c003c00040cd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 23171072677
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fc83c300fc3cd30c80c100c003c03340f2
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 23171088677
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0fc8f3233c8ff20f340c1033403c00c03300cf0c32
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 23427040677
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff233c83f20f0c0c130c803c00c03300cf0f32
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 23494240677
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc300f0c0fc00ff00ff0000c0c03000fc0003c
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80fc10c0c830c133ff00f010030730c1
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33b300e0c3383ff20cfcb33f203fcb3ff2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc0fc3ccf383fcecff3800ff
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 23503840677
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfc83032003040fc10c3c803fc03ff00ff0000c003f0000f00f01
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0fc3300fc33ce0ffc830ce0ff3800ff
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 23532640677
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c830103043c100f00fc00c00f00fc03fc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe0f0c0fff3f83fe30fbc3e33f8ffe
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 23535840677
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80f01003040fc1000f003fc000c003f003fc00ffc
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff003fcf0ff3cffc0fc30c3f833fe0fff8f03f
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 23759840677
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc8f0ce00fc8f3f203fc800c10c0c833fc000c0003c0fff0f0f2
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ffc3ffff0ffc33ff03ffc00fff03fc0ff303f38ffcef00fc03ff
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 23766240677
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8cf2f0c80c130c8f3233f033c3cf003c00c033030f0ffc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ffff383f333fff0ef33bff20fc8ff2f0383ce
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 23791840677
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf0fe03fcff03f003043032000c0003c0cff003f2
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 23798240677
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0fff0fbcfefff80c130c8cfc00c003c3ff03f2
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 23811056677
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd0c0cb33cdf033433cd3cf3700c1c00340001000c0003c00304c0cd
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 23811072677
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff20fcc0ff33c8fcd30c80c100c003c33343f2
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 23811096677
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10c3433c00c033000f0001
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3f230c8f3233c8ff2
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 24070240677
noncomputable def c1880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0c0fc00ff0003c000c0c03003fc0c03c
noncomputable def c1880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83032cc0cb30c133ff000c10c3040fc1
noncomputable def c1880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1880tll c1880tlr
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff03ffc0ff30ff3b3fce003fc33ce0c33b30cecffcb33f203fc83ff2cc03b33ce
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1880t⟩
theorem c1880tll_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tll.values = true := by
  decide +kernel
theorem c1880tlr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tlr.values = true := by
  decide +kernel
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1880tll c1880tlr (by decide +kernel) c1880tll_closed c1880tlr_closed
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 24079840677
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff20c0c830f200fc80ffc00304003c000c00ff000ff00fc1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03fccc03f0c33833ce0ff3800ff
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 24108640677
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c130cbc3203f03fc00c03f000f00c1
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 24134240677
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc83032cc0cb30c10030430c103f040ffc00ff0c3fc300f00030300c0003c303f0cffc
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff03ffc0ff30ff3b3fce003fc33ce0c33b30cecffcb33f203fc83ff2cc03b33ce
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 24143840677
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f203fc830320c3c803f203ff000c1000c0003c00ff00fc1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03fccc03f0c33833ce0ff3800ff
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 24172640677
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c32f0c83f20ff00c100c003c03f03c1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcc0ff33fcffe33fbcfe0ffbffe
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 24175840677
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc80fc10c0c80ffc000c0003c00ff000c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf03f0cff83ffe03fcc00ff
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 24393440677
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c30700103040fc00c003cc3f0c32
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 24425440677
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3f304c3230fb3c3
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 24451048677
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c3030403000f00cd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 24451056677
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0334c320f0c0c100c003c000400d
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 24451072677
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff000c0c30f0c00d033400100c003c0304c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 24451088677
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c83c30f340c1033403c00c03300cf0c32
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 24451112677
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c0cd00c003c0304c32
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 24451136677
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c303f70fd30cb3c3
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 24451152677
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c003c0304c32
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 24707040677
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33c8ff20f0c0c130c803c00c03300cf0f32
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 24806240677
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337cae6bbcc001803ad35189c80ebbcccdf203aef3189cae6bbcccdf2000227000200ebab800000000600002000048c627200022700022e6bab8
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139b8007caebe6e001f2b93988000382be620000e080c48007cae000075d58440004d756110000000c8040001d6e201000135b88040448000382
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1659286740) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e6b7336272001d71c00200075a7001875cd69c0064d735a74e6f35cf2baf9bcd73cae4e6e75cf2baf9b9d73cae031335cf2b800000eb713
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6eb9ae79ef9b80eb9e70312b9ae79d39bae6b9e7cdf335cd77c0c480eb9e7627275cd77f37c9d735df627335cd77d39b80eb9e7
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113557959) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52778450094) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b99d735cd603ac0038000), (unpackWindows 8 3 5 0xcdf2c4e6f9ba737001806240020000), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1659286740) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113557959) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52778450094) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 24812640677
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3e03043c130c80fc0ff03f000c00f000f0301
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c333fbcfe3ff80ff
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 24815840677
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f833fe003040fc10c0c803fc03ff00ff0000c003f0000f00f01
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffc30ff3c3fcf03f00f0c0fc3003fc03ff
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 25033440677
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfc0e0fccff3c3070010304cfc00c003cf3f0c32
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 25065440677
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f3c01030703c00c303000f0cfc
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3f304c32f0fb3f3
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 25091048677
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3fcc3f3cfcfff3f3370c1333703c00c003c0304c32
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 25091056677
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfccc320fccff333370c1c03400100c003c0307ccd
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 25091072677
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d33370c13307cc1c0f0c0100c303000f00c1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff3ffcf03ff3cc3f330cb03333cf3f3
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 25091096677
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fccf230c8f323fc8ccd030430d0cf00300cc003c0004fcd
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 25091136677
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f333f7cfd30cb3f3
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 25091152677
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fccffd30c80c100c003c33f7c3f
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
