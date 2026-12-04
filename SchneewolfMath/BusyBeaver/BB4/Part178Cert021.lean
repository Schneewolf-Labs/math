import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1849M : Machine 4 := unpackMachine4 8428869597
noncomputable def c1849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00f1
noncomputable def c1849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1849tll c1849tlr
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3c0cf3fcfff3333ccf3fccc0f3fcf8c3e0cf8f3ef0cfcf3
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tll_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tll.values = true := by
  decide +kernel
theorem c1849tlr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tlr.values = true := by
  decide +kernel
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1849tll c1849tlr (by decide +kernel) c1849tll_closed c1849tlr_closed
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 10988869597
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccff0ccf3efcf8cf330f8ccdf337c3c00c3c3003c433e
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 14828869597
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff3cccfff0ccf3efcf8cf330f8ccdf337c3c00c3c3003c433e
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 16108869597
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ccdf3340f100c3c30f0f3c0d
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc330cf8f3efcf8cf3
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 17388869597
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffcf333ffc333cfbf3e33cfc3ef334c3e03c4030f0c3c3c333433e
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 18668869597
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fccf3fcfbc33f3cc33ef334c3e03c4030f0c3c3c3334f3e
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 21228869597
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ef334c3e0fc7ffc03c4ccd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3ccffefcf8cfef0ccff3
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 23788869597
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef334c3e0cf80f100c3c30f0f0ccd
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc330ff8ffefff8cf3
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 25068869597
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e03c4ccdf337cfc3ff3c3c00c3c3033f3ffc
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f33fcccf3fcfbc33f3cfff3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 2028877217
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f103c30f000c3030f0c00f1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfef334c3ef0fbc33
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 3308877217
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccdf3340f100c3c30c3c4c3e
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 4589197217
noncomputable def c1860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c0c30f0c3cf0
noncomputable def c1860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd00340cdc337ccd
noncomputable def c1860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1860tll c1860tlr
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff33ccccf330c3fc3300cf033cf080c2c3083c230f8333
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tll_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tll.values = true := by
  decide +kernel
theorem c1860tlr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tlr.values = true := by
  decide +kernel
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1860tll c1860tlr (by decide +kernel) c1860tll_closed c1860tlr_closed
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 4589357217
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc3330f8c330c3f0c2f3340c2c3c4030f0c00f1333403e
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 4589517217
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b002030b0c23f37fcdf3343cdcf34002
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccc03330cfc33c3f83fec0f8c3e03fb3fe
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3ff0f033cccf0c3f30ffccc00f303cf0f
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 4589837217
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cfc03ff0003c430f0000c3f0300ccc03cf0
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3c0cc033303cccccc200f340fcd30308303e
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 4590157217
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8f3cd0ff34ffcd3c334fccd3ffc3fff0003c433cd
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f8c3c203f08cfc230308ccc20cc080f020fc0803c2
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff330cc3c0f0f0ccccf3330f0f8f0333f0cc3f33
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 4590797217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0ff0cc00f03cb0f230fb00f
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 4590957217
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc3ef0cf30f03c8ccdf3340f100c3c30c3c70f2
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 4591117217
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbccdc0cb0f100c3c3003c4ccd
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0f30f8c33f0cc30f
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 4591437217
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1ffc00f1c3c43f0cfc0cf000c3c30f3c0ff0
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcbfcdc0c80f20f373cdffc4ccdf334fcd
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333fff8c33f0cfcfecffb0fec0f8c3e33f8ffe
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffcccc0ff03cf0f
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 4591597217
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdc0c8ff1ffc4ccd33c7cf100c3c3003c43f1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfec3c8c3ef0fbc33
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 4591757217
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f8ff2ffc83f233cbcf2cfc80f2f337032c3c4030f0c00f133370f2
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fcc3cf0f333cc0f30cfc333ffb0fe0ffb3fefff830f
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 9708877217
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3037fff0003c7f3f00f3c3fcf00cfc03ff0
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8ffcd0c0f8f3cd3c334fccd00f340fcd
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cff330cc3cf3333c0ccfc3300ccc0f33
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 10989197217
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd3c334c3cd3033400f13003430cd00cc4f3f03ffc3f030000c0f0303c3c00f31
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0f0f0fcccf0330cccc030f030f83fc20c0f830c20ff340c020cf083033
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 10989357217
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe496000f49400000032810156000f49657f800018000000000600ab4800018092d200006000ff80038e8
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3724000d718dc9000cbaea7240032eba9c9000058e001e01c75f40004758302000a00016380000f58796
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3928687132029) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe496000120c06e007196a0156000120c0030e3ae62e5383d62928dca007ae62a72801eb98b94e000396a
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e01ebf8cdc9007ac5fa72401eb17f92b8000fb3000a01eb0bcdc9007ac2fa72401eb0bc0000e3ac3f
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3927076505103) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29543991882) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3a00f401c40018000), (unpackWindows 13 3 5 0x729c01b9c95e9ca1b94a7246e48007f24b015600180028000), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3928687132029) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3927076505103) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29543991882) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 10989517217
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cd3ffc000f13c33433f03cfc030f0000c3f0303c3c03ff0
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f03c3c333303ccc3f33030f8f0330ff340c020c0f80333
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 10989837217
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33400f13c334fff03cfc3f3f0fffc0fcf03c3c3f0f0fccc00030fc0c3fc30ffcc3fcf0
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f330ccccf3333fcccf033030f83c3e03008f3cd0ff34ffcd0c0f8fc33
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 10989997217
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00c3c0f0f0fc3c3fc30fccc3f030000c030300f0c3ff30
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c3340031003c4000d0ffc0fff00cfc0f3f0fcfc3fff0
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f83c3e030083c020c0f83fcd3ff34f3cd00f3433cd03f343002
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f333fccc330f0ccccf3333c0ccfc3300ccc0f33
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 10990157217
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0f0f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f0cd3f337fff03cfc3f3f03ffc000f1
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1877tll c1877tlr
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f330ccccf3333fcccf033030f83c3e030083fcd3ff3400020c0f8fc33
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 10990317217
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f00f3c3ff300c3c0f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337fff0003c400cdfcfc03ff0ff3c033f03cfc0fff0
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e000cc0c020c0f80c3e03f343fcd00f3433cd3cf34ffcd
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff330cc3c0f0f3cccc0f333f0cc03330cccc3f33
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 10990637217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0cd0ffc033f03cfc0fff00f3c030f03c3c03330000c3f0300fcc0fcf0
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0f0f03ccc03330cccc3f33030f80c320c0f80fcd00f3433cd0ff34f033
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 10990797217
noncomputable def c1880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331fcfc0fff0fffc3f0f0000c3f0303c3c0f3f0
noncomputable def c1880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3cf37f3cd0ff37f0cd003c7f00d3c33433cd
noncomputable def c1880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1880tll c1880tlr
noncomputable def c1880trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030f83c3e3c0ccfff2030c8f0f23cfc8303e
noncomputable def c1880trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c0f0f0fc3c330f0fcccff333c03cf30f
noncomputable def c1880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1880trl c1880trr
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1880t⟩
theorem c1880tll_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tll.values = true := by
  decide +kernel
theorem c1880tlr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tlr.values = true := by
  decide +kernel
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1880tll c1880tlr (by decide +kernel) c1880tll_closed c1880tlr_closed
theorem c1880trl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880trl.values = true := by
  decide +kernel
theorem c1880trr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880trr.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1880trl c1880trr (by decide +kernel) c1880trl_closed c1880trr_closed
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 10991117217
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13c334f3f0000c3f0303c3c0fff0
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f330cc3cf033030c8303e030f83333
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 10991437217
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0f0f0fc3c0fcf0fccc3ff30000c3f030ff0c000f0
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c334fccd0cf3400f1fcfc0fff0fffc003f1
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc3cfe3c0ccfc33030f83c3e3ff340c320c0f830fe
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3cc3c0f0f0fc3cfc0f0fcccff333c03c330f
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 10991597217
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33400f13c334fff03cfc3f3f0fffc0fcf03c3c3f0f0fccc00030fc0c3fc30ffcc3fcf0
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f330ccccf3333fcccf033030f83c3e030c8f3cd0ff34ffcd0c0f8fc33
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 10991757217
noncomputable def c1884tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf03c3c3f0f03f3c3f330000c3f030ff0c3ff30
noncomputable def c1884tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf34fccd0cf3400f1fcfc0fff0fffc0f0cd
noncomputable def c1884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1884tll c1884tlr
noncomputable def c1884trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8303e030f803f23ff340c32003c80ff2
noncomputable def c1884trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330f03c3c3f333f0cc33333ccccff33
noncomputable def c1884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1884trl c1884trr
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1884t⟩
theorem c1884tll_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tll.values = true := by
  decide +kernel
theorem c1884tlr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tlr.values = true := by
  decide +kernel
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1884tll c1884tlr (by decide +kernel) c1884tll_closed c1884tlr_closed
theorem c1884trl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884trl.values = true := by
  decide +kernel
theorem c1884trr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884trr.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1884trl c1884trr (by decide +kernel) c1884trl_closed c1884trr_closed
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 16108877217
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3330fbc3e0cffcf133340f100c3c3033c7ccd
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 17389197217
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3e30cc33f3308ccdf3340f100c3c30c037cc2
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 17389357217
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3330f8c330cffcc2f334cc2c3c4030f0c00f1333703e
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 17389517217
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bc02330bcc23f37fcdf3343cdcf34c02
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf033f0cc333f3f8ffe30fbc3e33fbffe
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ffccfcf3fc0ffc3f0cfff3f
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 17390797217
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c8c3ef0cfc3f
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 17390957217
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3330fbc3e0cffccd33c80f100c3c303337cf2
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 17391117217
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 17391757217
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33cbcf230f8ccd00c3c3003c7ccd
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33f3ffbffef0ccf3f
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 17391917217
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f8cf2f3c8c3e3337ccd00c3c3003c7c32
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3ff0cfc3f0cfccff
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 21228877257
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343ff00333000f10c3c03cf0000c3f0300ccc033f0
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f030cc033303ccc303e0333403cd03f34f033
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 21228877457
noncomputable def c1895tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0003f3f0f0ff3c3f3f0fccc3ff30000c3f030ff0c000f0
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30d0fc343c0d3f034330d00fc4300d033f03cfc003c4f00d
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1895tll c1895tlr
noncomputable def c1895trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc333cccc30fe0f3f8f0333ff34303e3c334fccd3cf343c3e
noncomputable def c1895trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc333f3ccfc3f3f030fc3c3f000fc303f3c0fcfc3f
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1895t⟩
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tll.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tlr.values = true := by
  decide +kernel
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895trl.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895trr.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 22508877217
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc033303ccc303e00f340fcd3c0ccf0cd0ffc000f10f3c00030fc0c030f00cfc00ccd
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 23788877217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0cfe3c0ccf0cd000c3f030003c4303e
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 25068877457
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc34fc0d3cc3400f10c3f03cfc3c037f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3f003fc3c3f00fcc303f0ccfcf3333c0ccfc330c0f8fccd3cf34ffcd0f0f8ff33
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 751453277
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0f8c3e30cfffd0ff73fd3ff7032
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 10988893397
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3330fbc3ef0cccfdf3f7c0c00c3c3003c403e
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 23788893397
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cccfdf3f7c0c00c3c3003c4c3e
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 3308893537
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f0fff0cc0f0f3f0000c33030fc0c00ff0
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff0f3fc03ff033fccc3f0f0fcf0ff333fc
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff7c0fd3c3f40ff1cfff0fffc003c7c03d
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c3ffe0fff4303e0cff8f033
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 4588893537
noncomputable def c1903tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x500133aac6b9b90000048c000004cd338940000002675894000009a671180000004ceb1180000000000018001567000001806b9a700000180015790000048c
noncomputable def c1903tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x735cd02675db82adcd9d533db8735cd9d533db82adcd02675db8735cd4cd33db86b9ae00133ab4000ab4cd33db82adcd4cd33db8000ab9d533db8
noncomputable def c1903tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1611531860261556) c1903tlll c1903tllr
noncomputable def c1903tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6b9ae4cea99dc6b9aeaa6699dc0156e4cea99dc5b9ae4cea99dc00005aa6699dc0156eaa6699dc0156e9a6699dc5b9ae9a6699dc6b9ae9a6699dc5b9aeaa6699dc
noncomputable def c1903tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x735d7026754ec2add79d5334ec735d79d5334ec2add7026754ec735d74cd334ec735cd000099e4000b74cd334ec2add74cd334ec000b79d5334ec
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 734439447012) c1903tlrl c1903tlrr
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24065251804) c1903tll c1903tlr
noncomputable def c1903trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x156eaa67bbb50156e9a67bbb55b9ae9a67bbb56b9ae9a67bbb5735cd00003c9d000059a67bbad000004ce23281000009d623281000ab00003c9d00005aa67bbad
noncomputable def c1903trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b9ae000006a6000059a67158e000054ceb158e5b9ae000006a66b9ae4cebbbb56b9aeaa67bbb50156e4cebbbb55b9ae4cebbbb5000050000058e
noncomputable def c1903trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1611534717926325) c1903trll c1903trlr
noncomputable def c1903trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xab000003836b9ae4cea96ce0156e001336d66b9ae001336d65b9aeaa6696ce6b9aeaa6696ce5b9ae9a6696ce6b9ae9a6696ce0156eaa6696ce5b9ae4cea96ce
noncomputable def c1903trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x735cd0000974f000ab4cd33747000ab026757472adcd0000974f735cd9d5337272adcd4cd33727735cd4cd337272adcd9d533727735cd02675727
noncomputable def c1903trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2029479421543299) c1903trrl c1903trrr
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23564781000398) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x26759d5334cd33001334ceb19a6714cea9aa6699a6690000900000), (unpackWindows 8 4 5 0x6b9ae5b9ae0156e735cd2adcd000ab0000500000), c1903t⟩
theorem c1903tlll_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tlll.values = true := by
  decide +kernel
theorem c1903tllr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tllr.values = true := by
  decide +kernel
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1611531860261556) c1903tlll c1903tllr (by decide +kernel) c1903tlll_closed c1903tllr_closed
theorem c1903tlrl_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tlrl.values = true := by
  decide +kernel
theorem c1903tlrr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tlrr.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 734439447012) c1903tlrl c1903tlrr (by decide +kernel) c1903tlrl_closed c1903tlrr_closed
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24065251804) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trll_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trll.values = true := by
  decide +kernel
theorem c1903trlr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trlr.values = true := by
  decide +kernel
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1611534717926325) c1903trll c1903trlr (by decide +kernel) c1903trll_closed c1903trlr_closed
theorem c1903trrl_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trrl.values = true := by
  decide +kernel
theorem c1903trrr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trrr.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2029479421543299) c1903trrl c1903trrr (by decide +kernel) c1903trrl_closed c1903trrr_closed
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23564781000398) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 3) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 16108893537
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff00ffc3cff3f3fc0fff0f0fcfc3f00ff0000c3f030fc0f033fc
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf0330cff83ffe3c3fff3fdffff4f0fd03fc7f03dfc3f4303e
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 17388893537
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e6b9aac2ade04cead00028133aac000099d62500005735894000b3ae6ab000066b11802aee0001231ed3800018000000000600ab3800018000013ac4601edb800048c
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15600267716f680099dc01575cd72f16f6d735cbc6bdb5cd72f0055a675cbc5bda99d72f0ab7e6b9ab42adf3ae6ad1ed7ceb9ab47b5f9ae6ad1af6a675cbc
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119433403060) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7b5e04cdb58ab7ceb96d6000b9ac5639ed780006a62ade04cdb59af68003b9d000a00016380558003b9d0000000ca0400056232815bda000ee74002ceb158e
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5bdb5cd5f9daf6d7357e76bda0025f3d6f6a6757e76bda99d5f9c055a6757c701575cd5f1c05580003832adf9ae5b59ed7e6b96d66bda0000e0d6f680097cf
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119514691286) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852875774428) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66b99d735cd533a8133cd633ac40048000), (unpackWindows 7 3 5 0xf6bcab7b5ed5bda02ac0028000), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119433403060) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119514691286) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852875774428) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 10988893597
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccff0ccf3efcf8cf330f8cfdf3f7c3c00c3c3003c433e
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 23788893597
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 23790341217
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f33f8c3e03fbcfef3f7c3d33f7c3100c3c3003c7c02
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 751461337
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15b3b631d1bd580002812b6b6c61fa1bd59ed3b446f573b4ed100569ed8c742b7b69db0b0000631ab142b7a03db0b0000635618000000000600ad480001806f56001ec50002db18d34
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15a000120c056e31aadbeae203da788002800068e000b8d59a3bab8da769e26f573b62384056e30fed56f567b623840568003ea50001ab0ca04ade800058d2b7b6c616f7ab28000382
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c6ad8c4ed83db18d5ad3b00f69da67b4c0038000), (unpackWindows 5 3 5 0x15bd015adeac0028000), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 751461357
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7ccc00c3c303333c31
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0fbcfd3cf7f3d33f7c32
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 751461377
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c3c30f033ccc
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 751461557
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e3ff7cfd0ff7ffdf0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 4591781217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3f7032f0cb0f1f0f7c3100c3c3003c4cfd
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03f3fe3ffbcfe30f8cfe0ffbffe
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 9711941217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3df3c7c3d0cf40f100c3c30f0c4cf1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3e33f7cfdf0cbc3e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 12271941217
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5567dbb304155c36ecc10001095ea940568003aa50000e85ea9415580eecc10000000ca04004edd0bc06d560000a04004c212bb800000000600ad4800018000127742f00ada800058d
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaf2774370aabcedd0dc2aaf30def6eaabcba1bdbaaaf27def6eaabcef7bdbaaaf2001f6eaab28000382000a0001a3800aedd05dd0556e84332400a9dd05dd002b0849776abc80fbdba
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91787553985) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b6bbdba0bc002ba109372b6b0dba0bcada9f6e82f002b0dba0bc00aef6e82f2b6a03ba0bc0004212717002a03ba0bc15580077170001093920c0003a104836d56001dc5c00a9f6e82f
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155ef7b7676d57bdedd9c155c37b76705567dedd9db559f7b7676d570dedd9db5580fb7670556e86dd9c056edd0857015a774215c0006dd0857055603edd9db55ba1b767
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31262807) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219668099) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdee1bd9f7b743603ee1093a10dba077437b7436e3edc03b80038000), (unpackWindows 7 3 5 0x56d400a80ad6d560aac0028000), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91787553985) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31262807) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219668099) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 22511941217
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c8ffdfff4c3ef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 23791941217
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 4591477217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf3c00f100c3c3033c30f1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cc3efff7032c0f8c33
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 4591797217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb03233cbcf2c3c4cfd00c3c3003c7cfd
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fffe0ffb3fe3ff8c33
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 8428917357
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f8cfdf3f4c3330f40f100f4c0c00c3c30f033c3d
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 8428917377
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3e00f8c3e30cc0f133f4c0c00c3c30f033cfd
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 21228917357
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc3efcf4cfdf3f7c33
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 21228917377
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ccc00c3c30f033ccc
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cff3ef0f833e3cfbc33
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 25068917257
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cff4c3e33f703dc3f7cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 25068917277
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3fb3fec0f8cfdf3f4c3e03c4fccff30ccc00c3c30f3330f1
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 25068917457
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 25068917477
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33f7cfd30f8ffc00c3c3033f00f1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 748933237
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f4c3ec3c7fcc03c4cfdcf330cc0f3000c00c3c300330fcc
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
