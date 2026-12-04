import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c957M : Machine 4 := unpackMachine4 6191988817
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb53a5636d280139db10000000ca040001d23281000a00016340f80009cd87be000273600078009cc00000000060000054e9180941800273620f80009cd8
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27353820000002de59efd80095e583f6002579650d80095e583de04e77065078139dc1001e04e77040f78139dc17bde04e77040fd80095e5
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1284797) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66a74837c2c9cd647c0f80000483832c000120df0b000048383de04adfba507812b7ee001e04adfb80f7812b7ee7bde04adfbad28012b7ee
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21690139857b4a0002599e0f7800982f941e00260bc007d4e982f001e00020bc0f7800982f7be00002c9e0f80000b2703e19a9ec9def7800982f
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544231254823) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30586774) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ca735a9d200273538000), (unpackWindows 13 3 5 0x3e1685a569420f83df003e1283e0f7bdef03de003e5060000), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1284797) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544231254823) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30586774) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 7725429037
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c203f80f100c0c3000f0c3d
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 7727029037
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd3cf0c3c0cf00f1ffc3cf03fc3c3000c0c3033c003c
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33ccfe0ff83f20ff4ffd03f8ffe
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 7726709077
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7f3c03c4c3df0f033c00c3c3000f0f3c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe303cccf03f83fef0c8cf2f3c8ffe
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8428949097
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7f3c03c4c3df0f033c00c3c3000f0f3c
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccf30cfc330ff8ffefff8cf3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 8172949197
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf130f4c3c00c033000f0331
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03cf0ffc3c0c3fcf40fe33f8c0f
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 9006709077
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0f0f4333d0fcf4303d0f0f000f1000f40c3d
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe3fcc800f2003f8fc323cff4fffd3c0c8f332
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3c33cfccf3cf3c330f0fff8300f0f03c3f0f
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 9711028817
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd0fcf4f0fd3f3f43c3d000f4303d030f4333d
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc330cff83ffe3c0cc00fe003c8303e0f0f80cfe
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3c33cfccf3cf3c330f3fccc300f0f03c3f0f
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 10477908817
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f4f3d03f4f3000c0c300cc00f1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f300cf03303c03ec3083c2cf080fe
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 10988948837
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e30fbc3ef3f7c3d33f403ef3c40f133c7c3000c3030f030c3d
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff3cfc3333ccc0ffff83fe3ff8cfefcf80fef3f8c33
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 10988948857
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ef3f4c3d33f403e03c4c31f0c7c0c00c3c30c0c70f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3ccc3333ccc0f3ff83fecff80fe3cfbf3ec3fbffe
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 10988948937
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3303c3fe0cf80fe30cccfd03c4c3d3030030f0c000cf03003e
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 10988948957
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc0fe0ff8cf300f8c3d33f7c0c00c3c3003c433e
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 10988948977
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e00f8c3ef0f8c3d33f7c0c00c3c3003c7cfd
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3ccc0ffff8c3303f83fe3ffbc33
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 10988948997
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc0fe0ff8cf300f8c3d33f7c0c00c3c3003c433e
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 10988949037
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbcfd00f833e03c4c3d00c3c30f0f0cfd
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccffff8c3303f83fe3ff8cf3
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 10988949057
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8cfdf3f403ef0c40f100c3c30f0f0c3d
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccffff8c3303f83fe3ff8cf3
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 10988949097
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbcfd00f833e03c4c3d00c3c30f0f0cfd
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccf30cfc330ff8ffefff8cf3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 10988949137
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccf33fccc0f03f83fe3ff403e0cf8c33
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 10988949157
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc0fe0ff8cf300f8c3d33f7c3c00c3c3003c433e
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 10988949177
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3e00f8c3e0cf8c3d33f7c3c00c3c3003c7cfd
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fffe30cc3fe33fbcfe3ffbc33
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 10988949197
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc0fe0ff8cf300f8c3d33f7c3c00c3c3003c433e
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 11118708817
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cfbc3200fbc3e30f4cfd00c3c3003c7cfd
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3ccc0ffff8c3303f83fe3ffbc33
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 11308949037
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03c4ffcfff0c3df3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf330cccf3303c3fe3ffbf3e0cf8f3e03fbffe
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 12269428817
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe00cc00f30f40fd00c0c3003c43c2
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 12271028817
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8033003c0fd0fc80f100c0c3030f40fe
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 12398708817
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfdf3c3ff000c3c30fcc00f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3cc80fe0ff8c0f
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 14124948837
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf130f7c3df0300f100c3030f0c0cf1
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 14124948857
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3dc0c4c3100c3c30f033c31
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 14125108877
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f4cfdf3f40f100c3c30f0330f1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffec3f83fecffbffe
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 14125268877
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3d00c4c3100c3c30f033c31
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff0ffb3fec0080fec3f8ffe
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 14125428877
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f4cfdf3f40f100c3c30f0330f1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 14125908877
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0c3ffc002003f803fe003c4303d000c0f0303c03030fd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 14126068877
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f4c3100c3c30f033c31
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffec0080fe0ffbffe
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 14126868877
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd30c7c3100c3c30f0300f1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 14127028877
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f703203c70f100c3c30f030c3d
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 14127668877
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd03c4cf100c3c30f033cf1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 14127828877
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c30f030c3d
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffef3c80fe0ffbffe
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 14188948897
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe30f4cfdf3f40f100c3c30f0330f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe0ffb3fe3ffb003
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 14252948897
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3d00c4c3100c3c30f033c31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff00330fccffcff8ffe03fb0fe0ffbffe
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 14380948897
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe30f4cfdf3f40f100c3c30f0330f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00cc3f33ffffe0ffb3fe3ff8003
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 14508948897
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0c3fc00fe00ffbc003003c4303d000c0f0303c03030fd
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 14572948897
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f4c3100c3c30f033c31
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffb003
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 14700948897
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc30ff00ffbc0033c00c303d0c3f4f00c000c0f030003c400fe
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 14892948897
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd30c7c3100c3c30f0300f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ccc3f33fcffec3f83fecffbffe
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 15020948897
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8cfdf3f40fe03c70f100c3c30f030c3d
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ff033cff8ffefff8c33
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 15212948897
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd03c4cf100c3c30f033cf1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffb033
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 14124948937
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff33f40fe0ffbc0c03c400c00c3c303030c3d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 14124948957
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4c3d00c3c30f030cfd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 14188948977
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3e30f7c3d33f40f133c7c3000c3030f033cf1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 14252948977
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c4c3dc0c4c3100c3c30f033c31
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef00cc3f0ffb3fef0f80fec3f8ffe
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 14380948977
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f8cfdf3f4c3e03c70f100c3c30f030c3d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccfffff80030ffb3fe3ffb003
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 14572948977
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14636948977
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 14700948977
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 14828948977
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f030c3d
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc33
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 14892948977
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e30f4cfdf3f7c3100c3c30f0300f1
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc33
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 15020948977
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f030c3d
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc33
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 15212948977
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef0ccc3d33f7c0c00c3c3003c4c3e
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 15276948977
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfd30fbc3e03c4c3d00c3c30f030cfd
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 15340948977
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef0ccc3d33f7c0c00c3c3003c4c3e
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 14124948997
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4c3d00c3c30f030cfd
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 14124949037
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c3ff3f4c3d33f7c3c00c3c3003c40fe
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14124949057
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff3ff80fe0ffbffe33f40f130f7c3c00c3c30f0c7cfd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 14125109077
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cf130f7c3df0f00f100c3030f0c0cf1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 14125269077
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3dc0c4c3100c3c30f0f3c31
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff0ffb3fef0080fec3f8ffe
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 14125429077
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cfdf3f400203c70f100c3c30f0f0c3d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3f33ff3fe03fb0fe0ff8ffe
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 14125909077
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33fcffe03f83fefffbcfd30f4cfdf0f0030f0c0c3c03c7c02
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 14126069077
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4cfdf3f40f100c3c30f0f0c3d
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 14126389077
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffe30ffc0233f7cfd03c4030f0c3c3c30f40fe
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 14126709077
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff3ff80fe0ffbffef3f4c3d33f7c3c00c3c3003c7c32
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14126869077
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33fcffe03f83fefffbcfd30f4cfdf0c4030f0c3c3c03c7c32
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 14127029077
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff3ff80fe0ffbffef3f4c3d33f7c3c00c3c3003c7c32
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 14127669077
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff3ff80fe0ffbffef3f4c3d33f7c3c00c3c3003c7c32
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 14127829077
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe33f7cfdf0c80f100c3c30f0f0c3d
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 14127989077
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff3ff80fe0ffbffef3f4c3d33f7c3c00c3c3003c7c32
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14188949097
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cf130f7c3df0f00f100c3030f0c0cf1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14252949097
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3dc0c4c3100c3c30f0f3c31
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffcff8ffe03fb0fe0ffbffe
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14380949097
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8cfdf3f40fe03c70f100c3c30f0f0c3d
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00cc3f33fc003cff8ffefffb003
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 14508949097
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef00fcfd30f4cfdf0f0030f0c0c3c03c40fe
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 14572949097
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f4cfdf3f40f100c3c30f0f0c3d
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 14636949097
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f0f0c3d
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc03
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 14700949097
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033ffbffe30fc0fe33f7cfd03c4030f0c3c3c30f43fe
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14828949097
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ffbc33f3f4c3d33f7c3c00c3c3003c40fe
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14892949097
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfcfd30f4cfdf0c4030f0c3c3c03c40fe
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 15020949097
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ffbc33f3f4c3d33f7c3c00c3c3003c40fe
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 15148949097
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4cfc00c3c30f0f3cfc
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 15212949097
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ffbc33f3f4c3d33f7c3c00c3c3003c40fe
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 15276949097
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe33f7cfd03f80f100c3c30f0f0c3d
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 15340949097
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ffbc33f3f4c3d33f7c3c00c3c3003c40fe
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 14124949137
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8c3f33fcffd0fc4c3d33f40fe
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 14124949157
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4c3d00c3c30f0f0cfd
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 14124949177
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8cfdf3f40f100c3c30f0f0c3d
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 14124949197
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4c3d00c3c30f0f0cfd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 17389588817
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2cf08fc2f008cfdf3f43c203f70f130f7c3000c0c3003c70fd
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffc3330ff0fffffb3fe3ffb0fef0f80fe0ffb033
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 17709588817
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f002003f8f3fdfcff4f002003c4303d000c0f0f0fc3c033fd
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc303ffc0fc33ff3fffbfffefc3f80ffe0fffbc033
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 16685908877
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc0080f130f4f3d3cc0c0c00c0c300cc0f0c
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffc203f8c3ff3083c2cc0bf02c30b3c2
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 16685908937
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0203f80f100c000c3030c3d
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 16685908957
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03f8c3f030bc02fc0bcc230f40f100f4c0c00c03303c30f3d
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 16685909137
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c572bd6ed16d5d6f5bb47c56004aed00f8deb7aac5b56004aed16d5caf5bb46adb7adeab22b68257aac03e2095eab000056f5180000000006000001af51806ada095eab22b6deb7aac
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf8800030200000025e58002caf548d000a00012340029af548d000b5bd5234007d6f5bc40000000ca040078006bc40000035eaf00005eb7abc001f2bd6f100005ea3281
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136166325172) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b6deb75d603e37add7580f882575d66ada095d75a2b682575d66adb7add759ab680d75d68ada035d759ab6800094a6ada000246a2b6800091a8ada00025280f880d75d6
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d5d6f56df7c575bd5b7d6d5caf56df5b566bd5b7df159af56df7c572bd5b7df1580066df5b560049b7c007d6f58a7001e6bd629c007caf58a75b560019b7df1580126df
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013268135) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99260310) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5eb704ae035eb7acaf535ea00480030000), (unpackWindows 7 3 5 0x7c4007c56d6adaf8ad6d58000), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136166325172) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013268135) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99260310) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 16685909157
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0fe30fc3c2fc0bcc2ff080fd30f4f3d3cf00300cc0c3c03c7c02
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 16685909177
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080fe03c403030f0c3d
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 16686068817
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f30f403003c7c02
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 17390228817
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf008c3d00c3c3003c4cfd
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc33
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 16750708817
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c8c3df0f4cfd03c4cf100c3030f0c3cf1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 16814708817
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cb0f130f4cfd30c7c3100c3c30c0c40f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffcff8ffe03fb0fe0ffbffe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 16942708817
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfdf0cbc3ec3c4c3d00c3c3003c4cfd
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccfffff80030ffb3fe3ffb003
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 17134708817
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfdf0cbc3e30f7c3d00c3c3003c4cfd
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 17198708817
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0c8c3d00c3c3003c4cfd
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc03
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 17262708817
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfdf0c8c3d00c3c3003c4cfd
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc030ff8ffefff8c3f
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 17390708817
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 17454708817
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c4c3d
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffffe03f83fe3ffbc33
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 17518708817
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 17582708817
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 17774708817
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 17838708817
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef3f7c32f0f8c3d00c3c3003c4cfd
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 17902708817
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 17391188817
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16687508937
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3fffcbf32f3c80fe3cf40f130f4ccc00c030c3f33c32
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 16687508957
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdcad6bb3c0000000ca040dc9d6bb3c6be2b5aecf000aad6bb3c6be203aecf1af89d6bb3c000000006000005a67180001a001ecf000a9d6bb3c
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ed338200000025a58006ad769e5035e0000e080001ed3382035e75da7140d7ad769c5000a0001234002da6748d000003da6d40002d769d5
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80622209) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1579d6b5da6e5e75ad76815780eb5da6e5e03ad769f179d6b5da001abb4f2f9f1780075da035e7b4e2780d7aed389e0000bb4ead9f1780eb5da
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaad767cf0372b5d9f3c00a9d767cf037275d9f3daf8ad767cf001b699de9daf880f67cf055eb5ad769b97ad6b5da001a0001e9daf89d767cf
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136659637722) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80647830) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5d8ebb00f65da67b4d6b59d6b01d7699c0038000), (unpackWindows 6 3 5 0xdc80156be206bc0068000), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80622209) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136659637722) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80647830) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 16687509157
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123400000032810001538ca062f58007bcc000000006000005ea7180001a001eef32f58007bcc
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25a59eb9800038200007bd4e0800000f7ab57c5e03deab639780f7aadce5e03deab40d78000382
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770339981) c1077tll c1077tlr
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce7203ddf5df1c80f77d78e7203ddf5c006dea77a7cbd6000267c00680007a76be203ddf5f39780075de7c5e001d77a39780075de8e727bd72f80d79ef589e6be27bd72f9f1c9ef5cbece727bd72fa2f5800099f
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89036438) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73deb7a9c0038000), (unpackWindows 12 3 5 0xce731ce5f1cb5f1ce5f1cbdf1781af001b97ae2f58000), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770339981) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89036438) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 16687509197
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30fc3ff03f8c3df0cbcfc00c0cfc03c4cfe
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 16751668817
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32f0fbc3d33f7cfd33c7cf100c303003c4c3d
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 17391668817
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 17391988817
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cfc3ef3f7c3230f4030f0c00f133f40fe
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 18157908817
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe00ff8f0fdfc3f7c002003c4303d000c0f030fc0c030fd
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffc00c303f3cffbf3fe3c00cf03f
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 18159508817
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff703233f43fd3ff40f10fc7cf000c0cf00fc0c3d
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc0303f83fe3ff8c3f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 18348948937
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0f100c000c3030c3d
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 18348948997
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc003300fc0303c4c3d00c000c30300fe
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 18348949037
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f7c3c00c3c3030f00f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc030ff8ffefff8c3f
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 18348949137
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ffbc0333f4ffd03f8c3f
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 18348949177
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03fbc0303c403030f0c3d
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 18348949197
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c0c3c03c40fe
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 18412948817
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f30f403003c40fe
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 18668948817
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0ccffefff8c3f03f8cfdf3f40f100c3c3030f43fe
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 18798708817
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc333ffbffe30fc0fef3f7c3230f4030f0c00f133f43fe
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 18988948937
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33cf40f130f4ccc00c030c3f300fe
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 18988948997
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe3ff40fe3cf43f130f4cfdff303cc3f30ccc00c00f0f3300f1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf30ccff33f3cfc3f
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 18988949037
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4cfc00c3c30f0f3cfc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 18988949137
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ff40fe0ffbc3f
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 18988949177
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffffef0cfc3f0ff8c3d03fbcfc00c0cfc03c4ffe
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 18988949197
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0ccc3d03fbcfc00c0cfc03c4c3f
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 19052948817
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffffef0cfc3f0ffbcfd03f8c3d00c00f133f4ffe
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21228948877
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe30cc0f130f40cc00c3c300f30cfd
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 20526228957
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d0cc40f100c00cc3330cf1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfc0fe00083020308cfe
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 20525268977
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080fe03c40300330c3d
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 20652948997
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f830303c40300330c3d
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 20972948997
noncomputable def c1104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4fccff300313333ccc00c00f003303cc
noncomputable def c1104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f7cf13cc7f3103c43f1
noncomputable def c1104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1104tll c1104tlr
noncomputable def c1104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefff40fe33f7cfd3ff4cfe
noncomputable def c1104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c1104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1104trl c1104trr
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tll_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tll.values = true := by
  decide +kernel
theorem c1104tlr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tlr.values = true := by
  decide +kernel
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1104tll c1104tlr (by decide +kernel) c1104tll_closed c1104tlr_closed
theorem c1104trl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104trl.values = true := by
  decide +kernel
theorem c1104trr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104trr.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1104trl c1104trr (by decide +kernel) c1104trl_closed c1104trr_closed
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 21292948997
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7c3d3fc4c3d3cf4cf13f300f1333003003c00cc0f303f1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcffe0ccccfefff40fe0ffbc3f
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 21420948997
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd03f8f3d0fc4c3d33f43cc3f300cc00c00f033300f1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff30ccccf330fcf3f
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 20524949037
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff03f83fe30f4cfdf3f4ffe
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 20972949077
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 21100949077
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 21228949077
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f130f7cfc0ff00fc00c3c3033f0ffc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 21612949077
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3e03c4c3d33f43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 21740949077
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0f80fe33fbc33
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 20525429177
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 20527029177
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe03c4c3d0fc83fc00c00fc33f0ffc
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe30fccff
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 20716949197
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f0c3d
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 20972949197
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd3fc4cf10fc4c3d0cc43fc3ff00fc00c03f033f00f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0f0c3fe3ff80fe3ff7ffd33f8c3f
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 21356949197
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40f10fc4c3d33f03fc00c03f003f0ffc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f33f83fe3ffbc3f
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 21805108897
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f080fe00fcc3d00c00cc03c40fd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 21805109097
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f8c3d00c00fc03c40fd
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 21805428817
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe30f403003c40fd
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 21806708897
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40fd33f43fd30f4cf13fc4fcc00c0ccc03c7c3d
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcffc3fccffcfff03f30fc3fe03f8cfe3ffbc3f
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 21806709097
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c0cfc3ff0c3d
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f03f83fe30fccff
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 21807028817
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0ff4ffd0fc80fd00c00f130f4cfd
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe30fccff
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 24428948877
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8c3df0f403e0f300f100c30300330cf1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f0ff8c030f0fc3f
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 24428949037
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d33f7ffc0ff0ffc03c40fc33f0c3c00c3c30f0f3cfc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c330fcffe03f83fefff80ff
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 24428949077
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe30f7c3d30f80f133c40fc00c30300ff3cf1
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbc030f0c0ff
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 24556948817
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f30f403003c40fe
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 24812948817
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3df3f7ffd33c4ff100c033103c4c3d
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ff83c330fccff
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 25068948877
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffb0fe0ffb03e33f7cfd03fb0f1ff300f1f330030f0c0ccc3f30c3d
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff30fcff3ffcc3f3fff8c33cfcc0ff
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 25068948977
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3e33f7cfdf0f80f13f33fcc3330030f0c3c0cf330c3d
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30fc0fff3fcff3f3cc3f3f0cc3fe3ffbffe33cfff3
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 25068949037
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c4c3d33f3cfc00c3c30f0f0ffc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffefff80ff
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 25068949077
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fef3f7c3e03f80f130f4cfc00c3c303ff0cfd
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ffffbc330fcc0ff
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 25068949097
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccc3d03f8ffc00c0cfc03c4c3f
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 25196948817
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcccfe3ff8c3d00c00f103f8c3f
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1337908897
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f080fe03c40300330c3d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 2617908897
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3d0f080fe30c7c3100c00cc00c40f1
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 3897908897
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c203f8c3d00c00cc03c4002
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 7737908897
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f080fe03c40300330c3d
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 9017908897
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3d0f080fe30c7c3100c00cc00c40f1
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 10297908897
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c203f8c3d00c00cc03c4002
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14137908897
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f43c203f80f100c0c300330c3d
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 15417908897
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f43c203fbc3100c00cc30c40f1
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 16697908897
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4c3df0f43cc00c303003300f1
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe30f80fe33f8ffe
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 20537908897
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0fe3ff43c20ff8c3d03c43f1033003003c03f00f30cfd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21817908897
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f080fe03c40300330c3d
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 2617909097
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f8fc20f0b3c2ff0b0f1f0c40f1c0c403003f30fc30c4c3d
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 3897909097
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe303cfc20f0b3c203fb0f130f70fc00c00fc03c7002
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 15417909097
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c00fcf0c4c3d
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
