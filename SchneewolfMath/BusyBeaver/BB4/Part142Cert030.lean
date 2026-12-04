import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1856M : Machine 4 := unpackMachine4 4790299217
noncomputable def c1856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00043010304ff000c0cf0f3c3ff0
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f37fcd00cbf0df03430d3c343cd
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1856tll c1856tlr
noncomputable def c1856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3fb3fe03cf03ecccb0f2cfcb33e
noncomputable def c1856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3fcfff3303cf0f
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tll.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tlr.values = true := by
  decide +kernel
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856trl.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856trr.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 4790307217
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc8ccf230fc80f320ff340332303c803c13ffc000c13f3c000303c3c00cf03cfc033cd
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0ffcc330f3c33c0cf3f0ffbcffef03fbc33e03cfbcf3ef33f833f3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 4790315217
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd03043cd3f34ff000c0cf0f3c3ff0
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb3f2c0fb0f20ccb33203c83f2
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3cff833303cfcf3
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 4790355217
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb03ec0c8332ccc83fd3ff7cf000c0cf00307ffd
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f3c3ff0f3fcfff303cccf3f3ccc0f
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 4790379217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2cccb0f2c0c8ffdfff43320f07ff00307cf000c0cf03fc03fd
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0f3fcccf3f3cf3feccfb0fe03cfff3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 4790387217
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f230fc803320cff43ffd03cc8fff000304f3f0000c0f0f003fc00fc1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c3f0f0ffcc330f3c33fcffe033cfc3fef00fbc0fe03ff833f3
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 4790395217
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc00c10f043f000c0cf0f3c0ff0
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb3f2c0fb332fff70320ccb0f2
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3c3f83fecff8cf3
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03cf0ffc3fccf
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 4793491217
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f23f3040ccd00cc8f0c1000c00330003040cc1
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33c330f3c33c0cf3f00fbc33e0ccf833f3
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 4793571217
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f8c3f233fc8c0f200cc80f32333c8ffc13cf040fc13c304003000fc000c13f3040cfd
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0ffcc330f3c33c0cf3f0ffbcffef03f8333ef3cf83f3ef33f833f3
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 8579043397
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc803330cfc0c00c000c30300c1
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3c00ffccc0f3f3ccc0f
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 8579115437
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00f0c3c0304f3000c0c30f0c3f30
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ccf30cc833303ccc0f
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 8607843457
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0efc040c10cc8c01f004c3c00c003cf0f0f01
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f003cc0ff03ff3303cfc3300ccc333ccfcf3
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 9859115217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0320cc80330034c0d00c00010307c0d
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcf33ccff3303cc00f
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 9859131257
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304301cc040c13030f0c00c0c303cc3001
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c33203f403230c8f32
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 9859131297
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd00304c03d030f7300c000c330300ccc0330c
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f303cc0cf3cc03cf03300cc8c033cc0cff033
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 14979051237
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323cf3433cdccf37f3cd00304c0ccf0333f0f0000c0f0f0c003300c1
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc333f3f3cffcf3cccffccf30f3cf0cf3f0cc80cf3333cf3cf3
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 14979051257
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0f3c033000c3c30fcc3ff0
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c10c07301c3073cc00070ccfc300cc0f33001
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0c83cd3f34ccd0c340cdf337fcd
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ff3cfff3fc3ffcf330ff0f3fcc80f333cfc3f
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 14979051337
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c000cc030f3000c0c30f0c3f30
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cc80f330fcccdc3300c10334fcd
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 14979051537
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f0ff0ffc303c33c3cf000c3c30fcc03f0
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcfcd0cc80f30f04ccd0ff33fc03043cd
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 14979059217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30337000d0030700c130037f0f000007f030000c0f0303c3c30001
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03200ccb0032fcf340032300c833cdccf34f0cd0c33730cdfc334f3cd
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf3333cff0f3cc3ccf0f3033ccc0f3f03cc00f330ccbc332c03cc30f3
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0fc333fcccfc303fcc0fcfcf30f3cf3cf3ff3ccf03f
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 14985467217
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc334f0cdc0307000d0c337f0f0c0007f030000c0f0303c3c000c1
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc332f0ccbc03200ccb0332fcf3400320cf3733cd3cf34c032
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33c3cff0f3033cf00f30c3cfc0cef0038c0ce003cf30f3
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03f0ccff333fff3cc303f0f3cf3cf33f3ccf03f
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 14988667217
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3430cdcc33433cdfc3c000c1000c0f0303c3c300c1
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30ccbc332c00380332fcf340032c00cb0332
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1877tll c1877tlr
noncomputable def c1877trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3f033800f3c03cfc0f3
noncomputable def c1877trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfc303fcf3ccfcf3ff3cf303f
noncomputable def c1877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1877trl c1877trr
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877trl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trl.values = true := by
  decide +kernel
theorem c1877trr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trr.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1877trl c1877trr (by decide +kernel) c1877trl_closed c1877trr_closed
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 14991867217
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdc030400cdc0337f0f0000c030303c3c000c1
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033bc3320003b03323cf37f3cd00cc8c332
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cf3333cff033000cc30333c0cc0cf3
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccff333f3ccff003fcf3ccfcf3ff3cc333f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 14998267217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c00c10334f3000c0c30f0c3f30
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc3380f330fc30e0cc800ec03b30e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 15001467217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3004f010307cf000c3c30fcc0001
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc3380f330ff00e00c8332003b30e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 15007867217
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332c03bccd3f37fcdf3c00c100c3c30fcc0ccd
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3f3ccff33c338c33f0cc0f3
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 15017467217
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cdcc034f0cd0cf373001000c3f0303c3c000c1
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fcc3cc0cf33c0fcc0fe00cc8c03ef00f830f3
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 15023867217
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3730cd0cf3400c1000c0f0303c3c030cd
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0cf3cc0fcf033300f8c0fecc0cff033
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 15030267217
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13334ff0ffc00c133c3cf000c3c30fcc03f0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3fecff80f3ccf80fe3f34332c0fb0fe
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 15033467217
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0304cc13f07cf000c3c30fcc3ff0
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcff80f330ff33e0ccb03e0cfb0fe
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 14979075277
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33cf03033c0c3cc3f3000c0c30f0c0cf0
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3cd3f37fcd3337ccdc3040cdc3343cd
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300fccf3f3ccff3c3c80f3ccc8f32fccb0f3
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffccfcf3f30ffc3f0cfff3f
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 14979075337
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f303fc0cf30cf340332000ff300c00304f0f0000c030303003000cd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 14979075477
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320030433cdccf34f03c000c0f0f0cc0f3f03c
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff30ff3c3fcc0ff00cc80cf30ccfc30ff
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 14979075537
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f03ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff333fc03ff0c3fc0c3f330fc00ff033fc
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1889tll c1889tlr
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff0ccfc3f3f00ffc0f320ff3403320cf373ffc003040fc103f340cf3
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 14979091237
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fcfcd0f04ccd0cc830c0fc3ff003c0030f0c3f30f3c00c1
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 14979091257
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cc8ccd3f340f30307ff00c33f3000c3c30f3c03c1
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 14979091297
noncomputable def c1892tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0c3fc30cf0cf3c303f0c3c0300f0c000c0f0f0fc3c30f0c
noncomputable def c1892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc80332c0cc8c332ccf34f3cd0030700c10cf37f3cd
noncomputable def c1892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c1892tll c1892tlr
noncomputable def c1892trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cfccf30f3cf3cf3033cf0cf3cc0ccf033fc0ccccf3
noncomputable def c1892trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fcf33ffccfc30fff0fcc333f00fcf03f330fcf333f
noncomputable def c1892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c1892trl c1892trr
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1892t⟩
theorem c1892tll_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tll.values = true := by
  decide +kernel
theorem c1892tlr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tlr.values = true := by
  decide +kernel
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c1892tll c1892tlr (by decide +kernel) c1892tll_closed c1892tlr_closed
theorem c1892trl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892trl.values = true := by
  decide +kernel
theorem c1892trr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892trr.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c1892trl c1892trr (by decide +kernel) c1892trl_closed c1892trr_closed
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 14979091337
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3323334fcd03cfff00c33f3000c3c30f3c00c1
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 14979091357
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f343320007ff00c33f3000c3c30f3c00c1
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 14979091377
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cc8fcd00c80f30307ff00c33f3000c3c30f3c0ccd
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 14979091397
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337fcc3c33f0cf3300c1
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1896tll c1896tlr
noncomputable def c1896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fcccc33ff3433200cfc33
noncomputable def c1896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c1896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1896trl c1896trr
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896trl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trl.values = true := by
  decide +kernel
theorem c1896trr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trr.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1896trl c1896trr (by decide +kernel) c1896trl_closed c1896trr_closed
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 14979091437
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcfcd0304ccd0f34332
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 14979091497
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00c10cf3ff0f0f3f3000c3c30f3c0f3c
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f3fcccf3f3cff330ccbc3303cfff3
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 14979091537
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f3f343c133343320cf3cf0ffc3f3000c3c3003c00c1
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 14979091557
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3323334fcd03cfff00cf3f3000c3c30f3c00c1
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 14979091597
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3323334fcd03cfff00cf3f3000c3c30f3c00c1
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 14979099217
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f343320307ff00007f3000c3c30f3c030d
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 14982307217
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc3323334fcd0c380c10fc3ff003c0030f0c3f30f3c03c1
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 14985507217
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c38fcd0cc80f30f07ff00307f3000c3c30f3c0ccd
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 14998307217
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc30e3f3433203cfff00307f3000c3c30f3c0ccd
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 15001507217
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8fcd00c830e0307ff00007f3000c3c30f3c0ccd
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15004707217
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c380320cc80f33337ff00307f3000c3c30f3c0fcd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 15014307217
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc3320f34fcd0cf80c13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 15017507217
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8ccd3f3433e3307ff00307f3000c3c30f3c0fc1
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 15030307217
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8ccd3f3433e0307cf0ffc3f3000c3c3003c03c1
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 15033507217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33e3f3433203cfff00307f3000c3c30f3c0ccd
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 15039907217
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33e3f3433203cfff00307f3000c3c30f3c0ccd
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 14979115337
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337fcc0307f0cf030f0cf33000c3fc3ff033c0030f0c3f30f3c0c0c
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f33cc33303cffcd0f34fcd0cc8ff3
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 14979115457
noncomputable def c1914tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x26ff002b5af0026ff00015af00013b002b5af0026efad6b55d4026ef002b55d4026ef056b55d40001b00073af0026ef000035cc4ddf1056b5ab04ddf1ad6b5ab04ddf100015ab0000000000018000139000039904ddf100000ab04ddf1002b5ab0026ef000155d4
noncomputable def c1914tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x4ddeb056b56554ddeb000156554ddeb002b5655026efad6b5e45026ef002b5e45026ef056b5e454ddeb000006554ddeb0000060d026ffad6b5af000000000032010001bad6b5af00013b056b5af0026ff056b5af00013bad6b5af0026ef00015e45
noncomputable def c1914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 116055038704) c1914tll c1914tlr
noncomputable def c1914trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xad6bcda70000900064c9f0000000e7cda7000001cebc48300000000643820000000c8748300000ad6bc48300137056b5e7d00009ad6b5e6d00137002b5e7d00009056b5e6d0000900073e650000000e75e6d00000ad6b5e6d00137ad6b5e7d
noncomputable def c1914trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9ad6b5bf30000900e75bf300009056b5bf300009056bcddf00137056b57d700137ad6b57d700009ad6bcddf00137000737d700137056bcfbf00137ad6bcfbf026efad6ac8af026ef002ac8af026ef056ac8af00137002bcfbf00137002b57d7
noncomputable def c1914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42807939090607) c1914trl c1914trr
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1369904203388501) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xad6b5056b5002b500e750001500073000640000300000), (unpackWindows 4 4 5 0x137026ef0000900000), c1914t⟩
theorem c1914tll_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914tll.values = true := by
  decide +kernel
theorem c1914tlr_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914tlr.values = true := by
  decide +kernel
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 116055038704) c1914tll c1914tlr (by decide +kernel) c1914tll_closed c1914tlr_closed
theorem c1914trl_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914trl.values = true := by
  decide +kernel
theorem c1914trr_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914trr.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42807939090607) c1914trl c1914trr (by decide +kernel) c1914trl_closed c1914trr_closed
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 3) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1369904203388501) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 14979115537
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0cf000c3c30fcc3cf0
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fcfcf0cfcf3f0ffc
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1915tll c1915tlr
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cfccf30ccc0f3ff37ccd0f34fcd0cc8ff3
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 14979131337
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc000c
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcffdf3300c133f4332
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 14979131537
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33203ccc3f0f04cfd3ff3ffc0304ffd
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 14982339217
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f0c3c333000c3030f0c3f30
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f307f01cfc3ff0f0040c1
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c1918tll c1918tlr
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fcf0ef03830efc383323ff7ffd33f7fc1f0f7f3df3f4c0e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 14988739217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fdfc0f4f0fdfc3f7f001000c3f0303c3c000c1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0cf3fc0fcf0f300cc8f00efc03bf0f3
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 14991939217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccff4f0fd0cff400c1000c0f0f0fc007f03d
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfff033033cf30333c03bf00ef00ccf033
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 15001539217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df307f01030403df0040013007f3000c3c30f3c0f01
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc3bc0e3c380f300380320cc8ffd33f7cfdfff4c0e
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 15004739217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf307c3dfcf7c01fc07f3000c3c30f3c00c1
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0efc380f30038c0efff40320ccbc0e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 15007939217
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40c1f307c3df007f30f3c3c3000c0c303cc3f01
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fcf3f00fff0e03ccc3ff0383323038ffd33f7cfdfff4f0e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 15014339217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40c1f307c3df3c3c0100c3c30fcc3f01
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff3e03ccc3f30fbc3e3ff7ffd0cc8f3e
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 15017539217
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40c1f307c3df3c3c0100c3c30fcc3f01
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff3e03ccc3f30fbc3e3ff7ffd0cc8f3e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 15023939217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3df307c3d33f7c01fc07f3000c3c30f3c00c1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cfcf3f0fff3ef0cfc3e0cc8c3e3cfbf33
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 15033539217
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df304c3df0f7c01fc07f3000c3c30f3c00c1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cfbf3e03cc33230f8ffd33f7cfdfff7c3e
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 14988747217
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff700323c3f7f0fd0cff400c10c3f7f030000c0f0303c3c330fd
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fc333ffc3cc0cf3cc0fcf0cef03ccf00e00ccbc00efc038f0f3
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 14991947217
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332f03f433fdccff400c1000c330303c3c0c0fd
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0cf3f00fcf0333c338c033cc0cff033
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 15004747217
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f4ffd00cbcf000c3c30fcc00c1
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fff0e303bc0e3c3bcce
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 15007947217
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff33bc0efc380f33ff40c133f7f3000c3c30f3c0332
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 15023947217
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd3ff7ffdf3c00c100c3c30fcc0cfd
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ffccc0f3fcfbcfef0cfcf3
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 15033547217
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3fbc3efcf80f33ff40c133f7f3000c3c30f3c0332
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 14979155277
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff703233f7cfd3ff7c0cfc33f3000c3c30f3c00c1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcffcff30ffc3f3cffcf33fcc0f3cccb0f233cfff3
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 14979155337
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c0cfc300c1f3c000c00c3c30fcc0c0c
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fcf3ffcfc0f33ff7ffd0cc8c3f
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 14979155477
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc0332033cc333f0030433fd000c0f0f0fc0f3f032
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 14979155537
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcffffd0ccbcfd0f04cfd3ff40f3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 14979171237
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303f0ffc000cfcc00f000c3c300cc3cf0
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cc80f330fccfd0f300c10f04ffd
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 14979171257
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff00f33cf000c3c30fcc03f0
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcffd03f4cfd0ff4332
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 14979171297
noncomputable def c1940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62afdbd512aa6807b7c8062a000d51018a807b7a8062bb7edea018a8f6f544000038ef09009b8f6f890026efdbe241b26800018000000000602aa68000180026e000e2400003e3bc24
noncomputable def c1940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31550003db55364000f6d40000003201aa9afdbe5b1b26bf6f96c0000fdbc805b26800396caa9a3dbe5b00006dfb7e0aa9bb7edf21b26edfb7c8aa9a000e5b1b268f6f96c
noncomputable def c1940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865761142728) c1940tll c1940tlr
noncomputable def c1940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6de43820000321d20c004edf1ddd0030fdbf7540048071ddd00000190e094d93f6fdb59364fdbf6d64d90f6fdb5c5543dbf6d54d90f6fdb5c554fdbf6d400c0f6fdd5
noncomputable def c1940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc0071aef0031b7c6bbd4d96dfb6bf936401edaff1556dfb6bf9365b7edafc004ede4b9fc55401edafe4d9000068fc5540001a3d4d9000068f00120192e7d4d9007b6bf
noncomputable def c1940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63468675) c1940trl c1940trr
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532151672245) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36fd807bdbe201c5fb78f6fdbc801900018000), (unpackWindows 9 3 5 0x18062b26c94d9364daa9b8aa80048000), c1940t⟩
theorem c1940tll_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tll.values = true := by
  decide +kernel
theorem c1940tlr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tlr.values = true := by
  decide +kernel
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865761142728) c1940tll c1940tlr (by decide +kernel) c1940tll_closed c1940tlr_closed
theorem c1940trl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trl.values = true := by
  decide +kernel
theorem c1940trr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trr.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63468675) c1940trl c1940trr (by decide +kernel) c1940trl_closed c1940trr_closed
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532151672245) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 14979171337
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cc8cfd3ff40f30f33cf0ffc033000c3c30fcc00c1
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 14979171357
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8cfd3ff43320c07ff00f33f3000c3c30f3c00c1
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 14979171377
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33233f4ffd03cfff00f33f3000c3c30f3c00c1
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 14979171397
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07fcc03043ccfc33ccc3f33ff00fc0ff033c0030f0c3f30f3c3c0c
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cfccf30ccc0f3fff7cfd0ff4ffd0cc8ff3
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14979171437
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33203ccc3ff3f4ffdfff00c133f7ffd
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 14979171457
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33233f4ffd03cfff00ff3f3000c3c30f3c00c1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 14979171497
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdfff03fc3ff00c1fcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcff330ccbc3303cfc3f
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 14979171537
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f3ff43c133f43320ff03f0ffc3f3000c3c30f3c00c1
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 14979171557
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cc8cfd3ff40f30307ff00ff3f3000c3c30f3c03c1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 14979171597
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f333f4ffd0cc83f3
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 14979179217
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cc83fd3ff40f30f07ff00307f3000c3c30f3c0cfd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 14988787217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc0cf30c0fc0fce0033803ce003cc03320cff400320030400303c0c0f0f00c3f4000e
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 14998387217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f38ffd0cc80f30307cf0ffc033000c3c30fcc0cfd
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 15001587217
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8ffd00c83ce0307ff00c07f3000c3c30f3c0cfd
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 15004787217
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3ce3ff433203cfff00307f3000c3c30f3c0cfd
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 15017587217
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3fe3ff433203cfff00307f3000c3c30f3c0cfd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 15030387217
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8cfd3ff43fe03043f0ffc3f3000c3c30f3c03c1
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 15033587217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0ff8ffd0cc80f30f07ff00307f3000c3c30f3c0cfd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 14979195237
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c0f0f0fc3c3c0cc
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8f3fdc030433fdccff7f3fd
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f3f3cffcf30ccfc3cf3c33ccccf3f33cf3cf3
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffffccfc0fffc3fffcfff
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 14979195337
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f3cfc33233f4ffd03ccfcc0c30cccf3c0030f0c3f30ffc00c1
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 14979195537
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc0cfc0ff3cf000c3c30fcc03f0
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfc3320f04cfd3ff40f3
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 16262243217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133073f0f007f0103c30f000c3030ccc03f0
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcf0e03ccc3f0cc8c0e0f04fc1ff0430e
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 16265451217
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c307f010304cc1f0073f0c00733000c3030c3c3301
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff03cc30e3c38c3f3cc8c320cc8c0d3f07fc13c34c0e
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 16268651217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2fc0340332303c8f0c1000c3c03000307f0c1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffcfcc333f3c3fc33f33cc3bf30e033ccf3f3
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 16271843217
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38300ecc038f0c1000c0f001003040332
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0cf3cc0fff033300cf30333c0ccc0f3
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 16278243237
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf0e0cc8c0e03cff01030400c00c0330f007cc1
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 16278243257
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f30380320cc8f0e0304301fc0400100c000cf007cc1
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 16278243277
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf0e0cc8c0e03cc0c1f307c0100c000cfc04032
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
