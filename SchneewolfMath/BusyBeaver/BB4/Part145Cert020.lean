import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c1810M : Machine 4 := unpackMachine4 9729516477
noncomputable def c1810tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab6aeb3b360002bb2ecd80262eb3b362ada806ecd8000aeb3b3622dabacecd8026201bb3622da800050cab6a0001432ada800018000000000600ada8000180000a00014322da806ecd8
noncomputable def c1810tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x328100016758a062dabb2e564ab6aeb39590098bb2e564ab6aecb9592ada806e5640262eb39590098806e5648b6aecbb362adabb2ecd88b6a01b95922dabace564
noncomputable def c1810tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40998464728) c1810tlll c1810tllr
noncomputable def c1810tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139759d140048dd9745001397662e40048dd98b9001367662e4004d9d67450013675a2e5b568000a990012375a2e400065d971500003759c5400059d9715015a0002a64004e5d68b9
noncomputable def c1810tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1316d9d9ac96d5b6766b253168dd9ac94c5b975ab25b56e5d6ac96d5a3766b25b568dd6ac94c5b675ab25b568003ac900139765d153168003ac94c5a375ab25b56d9d6ac9
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302173509) c1810tlrl c1810tlrr
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106783361) c1810tll c1810tlr
noncomputable def c1810trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6d5b6765d55316e5d97556d5a3765d55b56e5d67554c5a3765d55316d9d97556d5b6759d55b568dd67554c5b6759d55b5680037556d5b9766b2405680037554c5a3759d55316e5d6755
noncomputable def c1810trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b550dd993a4c5567664e9b5565d693a6d55675a4e931565d693a4c5437664e93150dd693a6d54375a4e9315000393a01540000c09b5500003026d54000e4e931559d693a
noncomputable def c1810trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878752335701) c1810trll c1810trlr
noncomputable def c1810trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ada80726ab0262eb49aac09880726ab8b6a0019aaeada80066ab8b6a01c9aac0003aceb270000ecbac9c0003ace4834c5597664e9b5565d993a0000ecb920c00280066ab
noncomputable def c1810trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dabb2eb37ab6aecbacdeadabaceb370262eb3acde2dabaceb370262ecbacdc002806eb378b6a01bacde2dabb326abab6aeb49aac098bb326abab6aecc9aaeada806eb37
noncomputable def c1810trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395177035435) c1810trrl c1810trrr
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878337100090) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311816653513) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19766cec8dd9cbad67586eb3b2e759c01b80018000), (unpackWindows 9 3 5 0x55b58b6a04c5b56a62d015a00240028000), c1810t⟩
theorem c1810tlll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlll.values = true := by
  decide +kernel
theorem c1810tllr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tllr.values = true := by
  decide +kernel
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40998464728) c1810tlll c1810tllr (by decide +kernel) c1810tlll_closed c1810tllr_closed
theorem c1810tlrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrl.values = true := by
  decide +kernel
theorem c1810tlrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrr.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302173509) c1810tlrl c1810tlrr (by decide +kernel) c1810tlrl_closed c1810tlrr_closed
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106783361) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trll.values = true := by
  decide +kernel
theorem c1810trlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trlr.values = true := by
  decide +kernel
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878752335701) c1810trll c1810trlr (by decide +kernel) c1810trll_closed c1810trlr_closed
theorem c1810trrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrl.values = true := by
  decide +kernel
theorem c1810trrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrr.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395177035435) c1810trrl c1810trrr (by decide +kernel) c1810trrl_closed c1810trrr_closed
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878337100090) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311816653513) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 12289516477
noncomputable def c1811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc310ccc430313c0c43c31fffc0300c3cfc3f3f03ffc03c0c
noncomputable def c1811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1811tll c1811tlr
noncomputable def c1811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff34c0020cf34f3cd0ff34f0cd0f33400f10fcc4ff310c334fccd
noncomputable def c1811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c0c0f00c3c330f0c0cc0c3330c08cf02000cc3c33
noncomputable def c1811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c1811trl c1811trr
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1811t⟩
theorem c1811tll_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tll.values = true := by
  decide +kernel
theorem c1811tlr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tlr.values = true := by
  decide +kernel
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1811tll c1811tlr (by decide +kernel) c1811tll_closed c1811tlr_closed
theorem c1811trl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trl.values = true := by
  decide +kernel
theorem c1811trr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trr.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c1811trl c1811trr (by decide +kernel) c1811trl_closed c1811trr_closed
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 16129516477
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc33f337002f0cfcf103c4cf1f030030f0c0c0cf0c4ccd
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 17409516477
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30cccc2f30bc33f3340f13334c0c00c3c30f0c7002
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 18689516477
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f034ccdf337c3100c3c3030300f1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 22529516477
noncomputable def c1815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c4f30cfcc30f0313c033f00c000c3f0300c030330c
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd3f3c7fcf13c3340cf10c3c4f0f1fc3c43cf1
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1815tll c1815tlr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cfc0c23330bccc23000bc0020f334fccdff334c0c2
noncomputable def c1815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcf333fc0cc03330cccff333
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1815t⟩
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tll.values = true := by
  decide +kernel
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlr.values = true := by
  decide +kernel
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trl.values = true := by
  decide +kernel
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trr.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 25089516477
noncomputable def c1816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0c0343c0d0cc34ff313c0c4fc313ccc400f1
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1816tll c1816tlr
noncomputable def c1816trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cccc0230c08cf023cf34ffcd3c3343ccd3f334c002
noncomputable def c1816trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cfc333f0fcfc003f003cc0cf300fcc0c3f
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1816t⟩
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tll.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tlr.values = true := by
  decide +kernel
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trl.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trr.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 795148477
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330ccc0ec00800ef03bcfd03c4cfd30c4030f0c0c0cf0c4002
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 25089556477
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd3ff7c3100c3c3030300f1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 772788477
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c40cc00c3c3030330cc
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cf3cec00800e0f38fce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 779188477
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0f133f7cfd30c7c3100c3c3030300f1
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33cf38fce033b0ce0f3bfce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 788788477
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1f0c7f31fc33cccff300f1
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c2c0380c2c3083c2fff700233f7cfd3ff7302
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf333f3bfcec3383cecf38c33
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 791988477
noncomputable def c1822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff30f0c3033c0cfc33cf03fc3f3000c3c3033c3ff0
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d3fc7ff10cf40f133c4f31f0c4331fcc7cf1
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1822tll c1822tlr
noncomputable def c1822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03b30ec3083c2cf0b002cc08ffdf3f43fdfff40c2
noncomputable def c1822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff3330cfc330ccf3ce3f3bccec338cce0f3bfce
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tll.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tlr.values = true := by
  decide +kernel
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822trl.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822trr.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 795188477
noncomputable def c1823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3ff303cfc3f3f03f0c3fc30000c0f030fc0c0ff30
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13f0c43f313fcc4f0310c0303c0c0c0c43c31
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1823tll c1823tlr
noncomputable def c1823trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf02300080c02330083ffd3c3f43cfd3f3f4fffd
noncomputable def c1823trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33000cc3033030cc0fce03c3803ce0cf383fce
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1823t⟩
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tll.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlr.values = true := by
  decide +kernel
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trl.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trr.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 807988477
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccffec0083fefff80f133f4c0c00c3c30f0c7cfd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 820788477
noncomputable def c1825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c3fc3ff03033cf000c3c3033c03f0
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c7fccf3303cc3f33c31
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1825tll c1825tlr
noncomputable def c1825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb0020f08ffd33f7cfd0ff7ffd
noncomputable def c1825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0ccffec3f83fecffbffe
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tll.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlr.values = true := by
  decide +kernel
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trl.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trr.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 823988477
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff10fc4ff133c7c3103c7cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33330cfc333ff83fecffbffec0fb0020f08ffdf3f43fdfff70fe
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 5889596477
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f133f7cfd30c7c3100c3c3030300f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30cfc33003f0cf
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 18689596477
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ff00233f7cfdf0c4030f0c0c0c03c4c33
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 3393492477
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd033c4ccf1003c7330c300c4c0f1cc03333300c0300330000c330300ccc0330c
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccf30330cccc300f3f308f0c233308f00233334c002303083033
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 3393508477
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf130334c03100cc40f310cfc03ff0000c330300c3c0300c
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3033030cc300f0cc080f0203f34c0023c0083f02
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 3393516477
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc337002c0c40f100c0c3030330f1
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3f333f308c330cccf33
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 8513444477
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00803330cc002c008c0c00c000c03c4c02
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 9793492477
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0230cc00d00c0c0c03c7002
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 9793508477
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c0200340cd0008f0c00c4f3000c0c3030300f1
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30ccf33003f0c2f308f020c0b302fc08033
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 9793580477
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0230cc03d00c0c0c03c7002
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 9793588477
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3302fc0b00200f40fdf008f0c00c4f3000c0c3030300f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3cf3330cc333303f3c23f0bcc2c308cc20f0bfc2
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 11092644477
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e30cf00200c0c0c03c7c02
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 11127844477
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cf00200c0c0c03c7c02
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 14913492477
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0083cd3f340f10c30f0c3337ff0f3c0ff0fcc0030f0c033033c0c0c
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc333ff08c333ccf3c2f3083c2c30b302fc080c23308fc2
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 16193492477
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337002f3c40f133c4ccdfc3030c3c30c0c00c3c30f033c31
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fff3330fc33f0cccc33f0cccc2030b0c2f308f33
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 16193516477
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c0c00c3c303033c31
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc33c00bc0230ccc3f
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 16193596477
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f30cfc33f0ff00233f7cfdf0c4030f0c0c0c03c7c02
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 21316644477
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00800e30cc0f100c0c0c0333002
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 21326244477
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c03000ccc0330c0f0000c000f0c03c3c0f0
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc7f0cc0c33330cc3c33000f1
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000e0c008f0020003bf3f10cfc733f13cfc4c002
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f000ff003f0c0fc3033f00380033c00cf3033
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 21332644477
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00800e30cc0f100c0c0c0333002
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 21339044477
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f10fc40cc00c00f03030ccc
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3300ff00e300bc020038033
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 21342244477
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc3300ff00ef00800e00cf00203c43f1033003003c0c0c3330c02
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 21358244477
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00803e30cc0f100c0c0c0333002
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 21367844477
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00803e30cc0f100c0c0c0333002
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 21371044477
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02030bc020fc7002cc080cc3330c0c00c00f03c300f1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0cccf3330fc33eccf803e330bcc2c0f8c33
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 21374244477
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0f803ec00bc02c0f80f10f30fcc03300300fc0c0c33303f1
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f0fccff303fc0f3fff8c33cff8cfef3f83fe3ff8cf3
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 22593492477
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330ffcc2fc0b0c230cfc0203370023c300300cc0c0c03c7302
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 22593508477
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c02f00830203c40cd00c0c0c3c33002
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc03f30fc033fc0b0c2f308c33
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 22593516477
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02c00bc02cc080f100c0c0c3c300cd
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc333330bcc230ccf33
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 22593588477
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330bc02cc0bf0203c40fd00c0c0c3c33002
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcf3330fc33fff08c330f0b3c23f08333
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 23892644477
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330fc0cec30bcc230cf302c00bc023c300300cc0c0c03c7f02
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 23908644477
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cf00200c0c0c03c7c02
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 1028644477
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00800e033003030300f1
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 1031908477
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x116980718b865a601c62e00003a8b61445a6000e2e196980038b8000a0001030002ba8b40c0000000060196980001800000ea2c60000000cb614
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8b0e3174d032c38c5d340cb000374d2a2c01c5d340cb007174d0000000ca04000516328165a638c62e1169c6318b865a718c62e00cb0000999
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196565928120) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x540dd4b2e00183752cb80cb462e9d101500000c080060006b2e2a2c38ba7440cb0e2e9d1032d18c5d34a8b006e9d1032c01ba744a8b462e9d1
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x117516cc00280065a3000b175168c0000dd45b3001838ba968054462ea5a00191752cb8006006ea5a015038ba968006462ea5a
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621801262) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724580898637) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8ba837523188e3100e318b8717006e751600180018000), (unpackWindows 6 3 5 0xcb1516001802a00028000), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196565928120) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621801262) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724580898637) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 1031916477
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b40002a64000000328100010caca04a8d00cd74c2a3438656e2e8d0e195b8ba340335d32e8b8e1942c000a38650b0a8b8e1942c46a60001030000000018076aa0000600002800040c00000335c500000e195b8
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x469c01c33ad1a980066a3001c01c33ad1740070d66469c001b4d80540070d66000a0019a8f534000030245d10caefa40540000302d3b4000e154a8d00039c1ba34000e7040ed000385501510caefa40070006d36
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3637031996057) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe1900e000180018000), (unpackWindows 13 3 5 0x69da03b57468a8d5d172a2e8d4d1a7000e45d002a00028000), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3637031996057) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 1031948477
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330038c0ec3f70f103f7002c0c70cc00c4c0c00c0c3003300f1
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 1031988477
noncomputable def c1862tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21cb8003a4c000b3d3d03000000cf814472e000e9300004f4f180000000006028a28000180872e0000600002800040c
noncomputable def c1862tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5b3d3d1900d6cf4f4642b5b3d3d190006cf4f4646a393d3e17010e4f4f85ce4393d3e170056cf4f464
noncomputable def c1862tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725395765340) c1862tlll c1862tllr
noncomputable def c1862tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11c84f4fcf06b513d3f3c38d44f4fcf000213d3f3c00d44f4fcf0471b3d3d1921c6cf4f46401513d3f3c0ad44f4fcf0
noncomputable def c1862tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15ba7e5a84002e9f96a1001ba7e5a86f450003995bd140000a0400000032810001a78ca0410e0000b99
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2321512987888) c1862tlrl c1862tlrr
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3905953264740) c1862tll c1862tlr
noncomputable def c1862trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10e69f96c10001a7e5b04a8e69f96c16a39a7e5b051c6e9f96a12b5ba7e5a85ad6e9f96a1e35ba7e5a861c6e9f96a1
noncomputable def c1862trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5e801cf4a80540000302e5e80001439a8e0073be90438000e77790e00039dd2a3801cefa790e0073be9
noncomputable def c1862trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3920879392449) c1862trll c1862trlr
noncomputable def c1862trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11c80073d72472039eb8fa1c80e7ae3e002001cf5c9ad40e7ae3e015039eb8f80d40e7ae3e2b5039eb8fb8d40e7ae3e
noncomputable def c1862trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x872e39e9f4f90e0e7a7c3472e39e9f4da8e0e7a7c3000a0019e8c0000e7a7c32a3839e9f0c10e0e7a7c3
noncomputable def c1862trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2321430297970) c1862trrl c1862trrr
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147511870) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57690527393) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73d00739e9e00180018000), (unpackWindows 26 3 5 0x390e021c6a3854721cba397e5e90e411c80010871a8e378d6b5ad2b5a06b4056800dbd15c6a1ad415a8035002a00028000), c1862t⟩
theorem c1862tlll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlll.values = true := by
  decide +kernel
theorem c1862tllr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tllr.values = true := by
  decide +kernel
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725395765340) c1862tlll c1862tllr (by decide +kernel) c1862tlll_closed c1862tllr_closed
theorem c1862tlrl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlrl.values = true := by
  decide +kernel
theorem c1862tlrr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlrr.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2321512987888) c1862tlrl c1862tlrr (by decide +kernel) c1862tlrl_closed c1862tlrr_closed
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3905953264740) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trll.values = true := by
  decide +kernel
theorem c1862trlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trlr.values = true := by
  decide +kernel
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3920879392449) c1862trll c1862trlr (by decide +kernel) c1862trll_closed c1862trlr_closed
theorem c1862trrl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trrl.values = true := by
  decide +kernel
theorem c1862trrr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trrr.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2321430297970) c1862trrl c1862trrr (by decide +kernel) c1862trrl_closed c1862trrr_closed
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147511870) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57690527393) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 1031996477
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f400fd003c43fcc000c40ff1003303ff00c03033f0000c0303003fc033cc
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fcc3033303ccc3f330f38000e3033b0ffdc0ff40ffd30008cfce
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 1035108477
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300080c020000803f100f3700020c3303c0c0033030f0000c000f00c03000f1
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c3303038000e3003b0f02330080f0233c08cc0e
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 1035116477
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc403cd0c3303ccc003c43cf00c03030f0000c000f0033c000cc
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333ccc0033300cc303300038c00ec0008c002c0f08cf0e
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 1035188477
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0000800f10c3303ccc00fc43cf00c03030f0000c000f0033c000cc
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33000ccc0330c0cc000e300380fc23000b03c2c3f08cf0e
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 1035196477
noncomputable def c1867tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x32074f55f3ca000053d57cf282a074f55f3ca000053d524a0c0000000000c0000003d5243000001400002830000000645214
noncomputable def c1867tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61f3d20c8160187db3000014061f28f0c8163d57db302a074061f3ca0c81d0187cf282a058f55f6cc0a8160187db30
noncomputable def c1867tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21500514088) c1867tlll c1867tllr
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x74a8157cf55d5632061f6dd5914a8157cf55d452a061f6dd5974a8157db7565632055f6dd5974a8187db7564000061f3d5150000187cf1404000055f3d5150000000031404c81d3d57ca6c2a074061f29b0c81d0187ca6c000015243140452a055f6dd59
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184843536681580) c1867tll c1867tlr
noncomputable def c1867trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x32058f55f30f8014a7cf560262a058f55f30f8014a0000060214a8187cf55d5d2a061f3d57558c8187cf55d404a00000181a
noncomputable def c1867trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x58c8187cf595852a061f3d65674a8187cf5959d2a055f3d65632058061f30f800120001a04614a8157cf5959632055f3d656
noncomputable def c1867trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184812468423742) c1867trll c1867trlr
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4800187e0e074a00061f838163000187e0e058c7cf55f8300529f3d57e0e074a7cf55f830052800187e0c00007cf5490381d28001881fa058c0006207e81631f3d581f9d2a00000186258c800000618a074a7cf5607e00528001881f800050001912b
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90847148251234) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 390465508857205) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x61f3d57c00187cf5587cf55f3cf549000180000), (unpackWindows 13 3 6 0x1632074a8052a032074a81d32058a8160004a058c81d28014a000140000), c1867t⟩
theorem c1867tlll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlll.values = true := by
  decide +kernel
theorem c1867tllr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tllr.values = true := by
  decide +kernel
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21500514088) c1867tlll c1867tllr (by decide +kernel) c1867tlll_closed c1867tllr_closed
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184843536681580) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trll.values = true := by
  decide +kernel
theorem c1867trlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trlr.values = true := by
  decide +kernel
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184812468423742) c1867trll c1867trlr (by decide +kernel) c1867trll_closed c1867trlr_closed
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90847148251234) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 390465508857205) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 1038244477
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f130300cc00c00f0c3c30cc
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c03803330cf002cfc4ff1ffc400e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 1044644477
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00800e033003030300f1
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 1047908477
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3103c4ccc3c300cc00c7f3003c3c3000c0c303cc0c0c
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccf30ec03830e00cf302c30b0020334ccd0c0800e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 1047988477
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4fcc3c300cc3330031
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2cc0b0c20f08ffd03f4cfd0ff7002
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38c330ccf0cec03830ecc383ce
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 2331044477
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 4891044477
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 6171044477
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 8731044477
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 11291044477
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 12571044477
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 17691044477
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 18971044477
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 21531044477
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 22811044477
noncomputable def c1881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003b002300b00e0fc4ccc03c4c0c00c00f00330002
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  decide +kernel
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 24091044477
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080f10fc40023c300cc00c00f03030ccc
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fc03330cc333c03830e030b0c2003b30e
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 25371044477
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300b30200080f10fc70023330f0c03303f000c00f03030fcc
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc33cf380333ccc30ecc3800ec30b3c2c03b0ce
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 1054244477
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33c00800ec038ccc03c4c0c00c00f003303f1
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 1060716477
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0033c03cf0cf3c030f0000c03030cc0c330f0
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40ccc0f33000cc0ffc33ff00c03030cc
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e33f34c002000f8c3cd00334c0cd00f340fcd
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc333303ccc303330cf80f3e33cf80333
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 1060796477
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1768ca0694a0eeda640000000ca04a8a0eeda642a32004e1700540eeda6445283bb699114c800385c00000335c500ec8000998000a00010300000000180cc1600006000004eed180000b3bb503294c800385c
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x294c80776c32a3201ddb0d14c80776c3000a0019a8c0540277cb64660000173800002776bb452801df2d80070006cb62a2801df2d80540000302a660000eeb40070013be5a660000163a94a0077cb6
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209033309101) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9dc03b80139dda00180018000), (unpackWindows 12 3 5 0xa5328a64a8cd294452854529982330001c02a00028000), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209033309101) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 1063908477
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1f330c3103c40ccc330c0c00c3c30f030ccc
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf33e3cfbf3e00fb03e3337ccdc00833e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 1063948477
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313333ccc30c40cc00c3c3030330cc
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0fbc3e30cf002c3c4cfdf3f403e
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1063988477
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe30cccfdc00803e0330c3100c3c3030300f1
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 2347044477
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e30cc0f100c0c0c0333002
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 6187044477
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f130300cc00c00f0c3c30cc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c03330cfc33300803e3fc7ff1c00b03e
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 8747044477
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e30cc0f100c0c0c0333002
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 11307044477
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x800f100fc400cc000c000f00c03030cc
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c30330003cc03e0c00b3002000f80033
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 12587044477
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c30330003cc03ecc008003e000ccc002003c403f1003300030003c0300c0c3303002
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 17707044477
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e30cc0f100c0c0c0333002
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 18987044477
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e30cc0f100c0c0c0333002
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 22827044477
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e30cc0f100c0c0c0333002
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 24107044477
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc20c308300200fc4c002cc00830cc0f330300c000c00cf00033000f1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f00ccc003f300fcc03e30cfb3cc2033083cc2000f83033
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
