import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c155M : Machine 4 := unpackMachine4 847364577
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c8033200fc43ccc003c4303203330c0cc0c330300c000c00cf000330cccc
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc030e0cc38300ecccc8000ecc03b330e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 847572577
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3333fc8f3233c800e0f340f10334c0c00c03303c30c32
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 847588577
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3333fc8f3233c800e30c80cd0f34f0c00c0c0c03c4332
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 847660577
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f43f1cfc4ff1f3300f100c0c0c33330f1
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21327684577
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c32c3c43f1cfc4cccf3330f000c00f030300f1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cc03f00cf03303ccf0e033830ec038c0ecc3b0ce
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 8527844577
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccff200383333cc80f130c8c0c00c03303c30cf2
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 22607844577
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200383f1cfc4ff1f3300f100c0c0c33330f1
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3c38033303830ecc3b033
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 793452577
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc00e30380cd0034c0d00c80f1f0300310030030c0c0c303030cf1
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 16664996577
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc00c40cc33303cc03c0c0c00c0c303cc0f0c
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcff2003830e0cc8f320fc40cd30c8cf2
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 215108577
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30334302003803100c0c3030300f1
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 855108577
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0033300cc000ecc00803020c03800020003400cd000c400300c0c0300c003c43002
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 791908577
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0800e0c38ccd3cc40f10334fcd
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 216708577
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c00c4f3000c0c30f0c3f30
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c30ecc3800e0334ccd0ccb00e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 856708577
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cc0cd0cc800e00c40f100c0c303030c0d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 216556577
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303800303c8c32f0c800e03340f10034c0c00c0c3000c4032
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1558476577
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c300c40f100c0c3030300cd
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 8470476577
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30031fc33c0c3c33cccffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3c3800e3038033333400d0334cf13cc40f13fc4fcd
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 21270476577
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00f0f3c0f3000c0c30f0c3f30
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff30cccf030f0cfc33ccc
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c172tll c172tlr
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0330ccc30e0038c0e3c38ccd00340cd0fc4f3103c4cf13fc4fcd
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 854636577
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c0c00c700c00c303030c0c0c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0e00cccc200340cd300800e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 854796577
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdf033400f130037c00d0c0300031000c03030cc0c3c031
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff03300cccf333000383033fc00830c2fc308f033
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2198476577
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d33c7cf10037c0c00c4c3000c303030300f1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c33333cc00f00ccc330038c0ef03bc33
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8598476577
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00e0ccccf300c40f100c0c3030300cd
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 11158476577
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03c03330c3ccf033000cc3033fc0cc000e0003400cd000c400300c0c0300c003c4300e
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 21398476577
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33cfc3f0c380cd003833300c4f0c3330f3000c0c3030300f1
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1048748577
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc00c40f13030f0c00c0c303cc0ccc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf3303830e30c8f320038f0e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 3862676577
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c4c0c00c0c30f0c0031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003b00e303fcfd03f70fd33f7002
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 3863476577
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7002003803100c0c3030300f1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 3863796577
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f002300800e00c40f100c0c3030300fd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 3865076577
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f403130c7c3133c3cf000c0c30f0c0c0c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e303fc0ffff7032f3f43fd3ff400e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 5526516577
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f400ec00c03100c0c3030300f1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 7704436577
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00c80fd33f400e30c4c0c00c7c3000c0c3000300f1
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 16663476577
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f7c02003803100c0c3030300f1
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 16665076577
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc00c4c0c00c0c303cc0f0c
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30e30ffff2f0cbf32f3c800e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 18326516577
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f400ef00c03100c0c3030300f1
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 18966516577
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc00c4c0c00c0c303cc0f0c
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff33003830ef0cfcf3
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 3863188577
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c2003803100c0c3030300f1
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 791988577
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c00c0c303cc0f0c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc00e3038f0e03f40c233c4ff100f43c2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 3864788577
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31303003130c7cf03fc3c3000c0c3033c3ff0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3383cecf383f200383fd03f4cfd3ff700e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 16664788577
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0cef33bfce003bc0e03f43fd0fcbf0e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 4118556577
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f400e0f0c03100c0c3030300f1
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 536476577
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c00c0c303cc0f0c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c380c303f433233c4ff100f400e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 4758556577
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c4c3130300310cc7cf03fc3c3000c0c3033c3ff0
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f30f3b3ce333f00e0338ffd33f43fd003b0ce
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 793996577
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383330334002003803103c4c0c00c0c30f030cf1
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 857996577
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c0340cdc33703103c4c0c00c0c3000c70f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333003b00ef008cc2f308c33
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 794388577
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303cc0ce0c0800e0f38ffd30f4cfd30c4030f0c0c0c03c4002
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 794796577
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383330334002003803103c4c0c00c0c30f030cf1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1306836577
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e303c00233c40fd003bc0c00c4c3000c303030300f1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 795092577
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 795108577
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c38fcd03c4ccd0008c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 795132577
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cccfd000800ef030c3100c3c3030300f1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 795148577
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e00cc0020038c0e30c40f100c3c303030cfd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 795172577
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038ffd3cc40f133f4002
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 795180577
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33000800e0c383fd03c43f133f4ffd
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 795188577
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e0f3800203c4cfd3ff4302
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 795436577
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccc0cd00c800ef0300f100c0c303030cf1
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 859436577
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccc03233c800ef0300f100c0c3030300cd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1307596577
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03030f0c03c3cf000c3c30fcc03f0
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c032003830e0fc4ccd30c4f3103c4fcd
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 2587596577
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340320038c3100c3c3030300f1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 3867596577
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00c80f200380f13034c0c00c3c3030c4ccd
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 7707596577
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00c800e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 10267596577
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00c800e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 15387596577
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303833f33340320038c3103c4c0c00c3c30f030cf1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 16667596577
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c7c0d3334c3100c3c303033c31
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc00ef0c8cf2f3c8c3f
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 20507596577
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30ccc03c3cf000c3c30fcc3ff0
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00c800e0c38ccd3cc40f10fc4fcd
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21787596577
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00c800e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 23067596577
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c800e00fcfcd3034f0d3334032
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1307676577
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30383cf0cc8cfd00c800e03c40cc30c4c0c00c3c30f030cf1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 3867676577
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383cf00380320cc8c0e33c4c3103c4c0c00c3c30f030cfd
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 7707676577
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0320038cfd3cc40f13ff4f0cffc0c0cfcc0030f0c0330f3c0c31
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 10267676577
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0f3c3320038c0e33f4ffd03c4cf13fc4032
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14107676577
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e0c38ffd3cc40f133f4032
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 15387676577
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40320038c3100c3c3030300f1
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 16667676577
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccce3f3800e33f4ffd00c830e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 20507676577
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30cccf3c03f000c3c30fcc3ff0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00c800e0c38cfd3cc40f10fc4ffd
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21787676577
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00c800e0c38cfd3cc40f10fc4ffd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 23067676577
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ffcffd00c83f230c40f100c3c303030cfd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 155916577
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c0c40f100c0c3030330f1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc03f0c800ec03bc03
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 155996577
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032c0c40f100c0c3030330f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc03f0c800ec03bc03
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 731988577
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf330038c0e3ff40320cc8f0e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 795988577
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1ff33c31fcc7cf1
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333ccfce333bcce0f3bfce
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 476740577
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x380c30ff4cfdf3f403203c7c310cc4cf000c3c303033c3d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 796652577
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03ccc0d00c800ef0300f100c30303030cf1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 796732577
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cccfd00c800ef0300f100c3c303030c3d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 159108577
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c0340cdc33703103c4c0c00c0c3000c70f1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f003300fc03003b00eccc8f32fcc8003
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 222772577
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310c030030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000c80c320003833cd0fcc400f10c3343fcd
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 222868577
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c3ce000c00e03c83f20338ffd30f4cfd30c4030f0c0c0c03c4032
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 542748577
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c032003b00e30c40f100c3c303030ccd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 542772577
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0320038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 542788577
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00e0c38fcd03c4ccd00c8c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 542860577
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c800e0c383fd03c43f133f4ffd
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 542868577
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000c03203c4cfd3ff400e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 797772577
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803333340023008c0c30c400c00c3c30c0300f1
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 797932577
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d3334c023030c3100c3c30c0300f1
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 798092577
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccd300800e3030c3100c3c30c0300f1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 799372577
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330ccccc30f0c0333cf0c033f3000c3c3003c0c0c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e00cc3323cc800e3334fcd3cc40f10fc4c32
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 799532577
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0320334ccd30c8c0c30c400c00c3c30c0300f1
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 8476836577
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f333400e00ccc3103c7c3000c0c3030300cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 21276836577
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f313330c0c3c30fcc3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc00e0c383cd0fc4ccd3f34033
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 797012577
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff03033f3000c3c300cc3cf0
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0020038ccd30c4f3103c4fcd
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 797172577
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030cf3c0ff0ffc0f30fcc3c3000c0c300cc0cf0
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f34fcd00080f1033433100c4c313cc4ccd
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 797332577
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380033030080302003083031003c4300c000c0f03000c3030cd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 797812577
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 797972577
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcd000800e03c40cd00c4c313cc4ccd
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 798132577
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 798292577
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 798612577
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3403200380cd30c4f3103c4ccd
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 798772577
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0320038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 799412577
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0c03c3cf000c3c30fcc3ff0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc032003830e0fc4ccd30c4f3103c4fcd
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 799572577
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0320038ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 799732577
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f2003803203c4ccd3f340f2
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 799892577
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c0c30f0cf3c3ff000c3c30fcc000c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e00ccccd03c4c0d3c34fcd
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 796868577
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8476876577
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00380333334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 21276876577
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30ccc03c3cf000c3c30fcc3ff0
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f003830e00ccccd3cc40f10fc4fcd
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8476892577
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003ccfd0038c0ef030c3100c3c3030300f1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 21276892577
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c03c3cf000c3c30fcc0c0c
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0e0c38f0e33f4ffd3cc40f10fc400e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11036908577
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00ef03803330c40f100c3c303030cfd
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 25116908577
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff0380330fcc0f133f4c0c00c3c3030c400e
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 8476916577
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f400e00ccc3100c3c3030300f1
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 21276916577
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff003830e03c4cfd3ff4033
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 797092577
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f33ff03030f0c03c3cf000c3c30fcc03f0
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302003830e0fc4cfd30c4f3103c4ffd
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 797252577
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30f0c33303ccf3c3ff000c3c30fcc0c0c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0800e0c38cfd3cc40f10fc4ffd
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 797572577
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f30c08cfd3ff400e03c43cc30c4c0c00c3c300330c3d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 797892577
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020038cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 798052577
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33303ccffc0c0c3c33f30f3c3c3000c0c303cc03f0
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380333ff430200383f103f4f3100c4c3103c4cfd
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 798212577
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038ffd3cc40f133f4002
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 798372577
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020038cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 798692577
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33303ccffc0c0c3c33cf00fc3f3000c3c3033c0ff0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e00ccffd0cc800e0fc4cfd30c4f3103c43fd
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 799172577
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f3133303cc3f33ff03033f3000c3c30f3c0f0c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3003830e00ccffdfff4cfdf0f7f3df3f4332
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 799492577
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc03c3cf000c3c30fcc3ff0
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc332003830e0fc4cfd30c4f3103c4ffd
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 799652577
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3320038cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 799812577
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f2003833203c4cfd3ff40f2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 799972577
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0c03303ccf3c3ff000c3c30fcc0c0c
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc800e00cccfd03c4c3d3cf4ffd
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 796940577
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ff400e0c38cfd3cc40f10fc43fd
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 2076948577
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc30c7f0cf030f0cf333cf0ffc033000c3c30fcc0c0c
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc00f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 5916948577
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc00f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 8476948577
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc00f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 12316948577
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc00f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 16156948577
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 18716948577
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4ff1ffc4cf1fcc40f1f3c7c3d
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333f3bfce00ccccef338f0e303bc0efc383ce
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcff3ffcccf33ccff33f3cc03f
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21276948577
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc313f33fcc3330f0cfc33ccc3033cf0ffc3f3000c3c3003c3c0c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc03f0f3830e3c380330038cfd3ff43f103c4cf13fc4c0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 22556948577
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f3c383ce00ccffd0038ff103c4cf133f4c0e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 25116948577
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40f1ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f00cc0ce0f383333038ffd0038f3d3fc4c3d33f4f0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 8476956577
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00e00cccfd3cc40f13ff4f0cffc0c0cfcc0030f0c0330f3c0c31
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21276956577
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30cccf3c03f000c3c30fcc3ff0
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff003830e00cccfd3cc40f10fc4ffd
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 8540964577
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc020038c0ef0300f100c30303030cf1
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21340964577
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c03c30f000c3030ccc0c0c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0e0c38f0e3008f0233c43f13fc400e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 22620964577
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc020038c0ef0300f100c30303030cf1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 861172577
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc303c0c0cc333ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33000380c0e0c008c3cd33f343c02033340cf130334cf31330c4c331003c4cccd
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 861188577
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc334c02c0c40f100c0c3030330f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc00ecc08f02fc0b00e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 861196577
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b00d03370cdc0c40f100c0c3030330f1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033f30800ec038c33
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 861212577
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cf00ef00800e00cf0fdc3c40fdc0c403030c0c0c03c4c02
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 861268577
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c02c0c40f100c0c3030330f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc00ecf08fc2ff0b00e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 862612577
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330c8f320038fcd03c40cd3334032
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 862628577
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e30c8ccd3f34f323c33ff03033f3000c3c30f3c00f1
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 862692577
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33303ccffc0c0c3c33cf00fc3f3000c3c3033c0ff0
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e00cc3323cc800e0ff4ffd03c43f133f4c32
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 862700577
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc800e0c38ffd0fc4cfd0ff4c32
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 862772577
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0fc30300cfcfc3fff00f033ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0e000cc3c323ff34303200038f0cd3f334ff313f0c4f331003c4f3cd
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1181236577
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333ccc330f380330ccc00e0cf40c203c40303030f0c00f40ce
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 1182020577
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x380330ff4cfdf3f40c203c7c310cc4cf000c3c303033c3d
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 1182748577
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2cc337330d0c334c032cc03400f10c034300c000c0f030cc0c4330d
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf3033000cc303300cccc0ce03338c00e333c8000e00338ccce
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1182772577
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c0c30f0cf3c3ff000c3c30fcc000c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300c80f20038ccd03c4c0d3c34fcd
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 227908577
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80f100c0c3030300cd
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 867908577
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13033c0cf333cf03fc3c3000c0c3033c3ff0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff803e30f8fcd33343cd0c0833e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 804708577
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30200f833e33343cd3cc40f10334fcd
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 229508577
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c0f8cc3fccb3323cc803ec3370f10334c0c00c0c3003c4332
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 869508577
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdff33c0cf3300f1ffc3cf03fc3c3000c0c3033c0c0c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0f803e30fbfcd0f34fcd0cc833e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 870308577
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e3f343320334ccd0f3403e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1571276577
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0f100c0c3030300cd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 8483276577
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e0cccccd03c4cf1033403e
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21283276577
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf333f0c3333c0cffc0c0c3c33cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf833330f8fcd00f833e3334ff10334cf1ff300f10fc43cd
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 867596577
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b00d03370cdc0c40f100c0c3030330f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33f30803ec0fbc33
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 867756577
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33c0fbcc200f8333c3370f10334c0c00c0c3003c4cc2
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 8611276577
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f833333cc0f100c0c3030300cd
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 21411276577
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3330fcc03c4ff000c0c3033c0c0c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf300f833e0cccff3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 18339316577
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00c0f100c0c3030300fd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 18979316577
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ccc03c40fdf3c0c0c00c0c3033c0ccc
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3cfbf3efff403e0cfbc33
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 3875988577
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3030300fd
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 16675988577
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f333c0c3330fccffc3cf03fc3c3000c0c3033c0c0c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe3cf8cfe3ff803e30f8ffd33f43fd0f0833e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 804788577
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30ccc3033c0cf333cf03fc3c3000c0c3033c3ff0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0ccc33e00f8c3e3cf83fd3ff40fd33c4ff133f43c2
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 3877588577
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc0f8ccfffcb3f23fc803ec3f70f103f4c0c00c0c3003c43f2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 16677588577
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f103f4fcc3333cccff30c0c3fc3ff033c003030c3c30f3c3c0c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fefcfbcfe3ff833e30fbc3e0fc83fd3ff7ffd00f8f3e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 870388577
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30ccc3033c0cf333cf03fc3c3000c0c3033c3ff0
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe0cf8f3e0ff83f200f83fd03f4cfd3ff4c3e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 4131356577
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c0f100c0c3030300fd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 16931356577
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f803e30f83c303f7c0c03c7c3000c0c303030cfd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 8547356577
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cffc0c0cf030f30fcc3c3000c0c300cc3cf0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf3cf8cfe3ff8ffd00f80fdff300f133f4c3e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 21347356577
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f33fcc3330c0cf033ccc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffccfe0cf8f3e3ff8ffd00f8cfd0fc40fd0ff4c3e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4771356577
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcf03e0fccff3c3f70f103f4c0c00c0c3003c403e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 17571356577
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4c0c00c0c30f0c3c0c
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffcfe30fbc3e33f83f3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1319852577
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccd300803e3030c3100c3c30c0300f1
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 7719852577
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccd300803e3030c3100c3c30c0300f1
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15399852577
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccd300803e3030c3100c3c30c0300f1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 16679852577
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccd300803e3030c3100c3c30c0300f1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21799852577
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccd300803e3030c3100c3c30c0300f1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 2601452577
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e033c00d3334c323030c3100c3c30c0300f1
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 3881452577
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccd30c803e3030c3100c3c30c0300f1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 7721452577
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc030c0ccc33f3000c3c300cc3cf0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8f3200f8ccd30c4f3103c4fcd
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14121452577
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccd30c803e3030c3100c3c30c0300f1
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 15401452577
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1c030c0c00c3030f0c3c0c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0f80ff30cbc32f034ccdf33403e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 16681452577
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337c3103c4c0c00c3c30c030c31
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e30cbc3200fbc3e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 20521452577
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xbbdec000003247bdeb00000498bbdeb000004987bdec00000324000050000030c001ec0000030c0000000000180001eb000001800000001a391800000501a3930c
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf0000362d00000347232810000f000005990000f01a39599001eb000d1d64002eb000d1d640001701a39a3c03deb0000694405deb000069440000000003281
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64452008508) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2ef000d27ae00000000067960000034726796001ef000d27ae0001701a395d1001ef000d15e905def0000962d03def000065c905def000065c9002ef000d15e9
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ef000d1cbf0000034734bde00000000d1cbf001ef000d1cbf05def000068b20001701a3a7ae0000f000068b203def000068b20000034734bbe
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64452011950) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68096706516525) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x1a39000d10000600000), (unpackWindows 7 4 5 0x17002ef05def03def001ef0000f00000), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64452008508) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 3) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 3) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64452011950) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 3) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68096706516525) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 3880996577
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf103c4c31f0c70f13330c0cf0300f000c3c30c3c3ccc
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfb00fccfbc3e0cf8f3ec0f803200f8ccd3fc7ff1f334c3e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 3881316577
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3700f10c3343031000c0f0300c03000f1
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033f0ffe3003f003e303c833f2000f80ffe
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 12070436577
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333403e300cc3100c3c3030300f1
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
