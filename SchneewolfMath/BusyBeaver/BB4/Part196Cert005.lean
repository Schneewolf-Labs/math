import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c332M : Machine 4 := unpackMachine4 1816647397
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f1c3333cc00c73f0c03333000c3030c3c330c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf03303cf0f00383ce3fc40f20fc8c03
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 1845447397
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3f200f8f0303c70cccf3300c00c00f0cc303f1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 1848647397
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00f8c0303c4030c0303f2
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1858247397
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf300c00f03c4030c0303f2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 1986255397
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f230cc0f100c3c30c030ccd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 1986279397
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc333fcbff2f0cc3f23337ccd03c4030f0c300cc3c73f2
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 1986295397
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c03330ccccd03c40cd0fc830cfcc300c0cc003030c3c303cc330c
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 1986319397
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccffc300cc333cf000c3c3003c03f0
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ccc30f333c3f20fc4ccd3f34c33
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 1986375397
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf33ff0c0330ccf3c03f000c3c3033c0ff0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3333cccccf3ff43f20fc4cfd0ff4c33
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1986383397
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70cccf33ff000c3c30f3c300c
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c3f233f43fd3ff4c33
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1986399397
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333ccc33300c0330ccc3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0c3cf330fccccf30ccffd0fc8cfd03c43f10ff4333
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 2059847397
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c300cf0c70f1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcceffcb00e3338c33
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2069447397
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c03330cc0ce03c43f23338f3130c7c310c300300cc300ccc33f31
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 2075847397
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c70cc00c300ccc333cc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf30ccf33333ccce00c83f20c38fce
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 2091847397
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccccf33fbcfe30cfc320fcbc3100c300c03c7c3e
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 2101447397
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3303cc00c03f0c0333cc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3333cccccf0ff8ffeffc43f233f8c33
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 2114247397
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33f0cfc3200c300c03c43f2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 2178247397
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30cfc3303c4030c0303f2
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 2306247397
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf30cc3f10fc8333cf300ccc33300c00c00f0cc300f1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 2370255397
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc803330cc0f100c000cc0300cd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 2370279397
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33003c0cd00c300c03c43f2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 2370295397
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03343f230cf30c00c0330c0300f1
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 2370311397
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf330fc8c3333cc3cd03c40cdc330030c03330ccf30332
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2370319397
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c330ccc0f100c300ccc300cd
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 2370335397
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c33003c0f100c300c30300fd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 2370375397
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc0fd0fc8f3303c70cccf3300c00c03f0cc303f1
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2370383397
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc3303f43f23ccf3cc03c730c00c300cc3303f1
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 2370391397
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c3303c4030c0300fd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 2370399397
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3ccc3f230cc3f30fc73cc03c730c00c300cc3300fd
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 2453447397
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce30cf30c00c0330c0300f1
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 2456647397
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c730cc3333ccc3c33f000c3030ccc300c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf33303cf0f03383ce3fc40f20fc8c33
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 2485447397
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3f203f8f3303c70cccf3300c00c03f0cc303f1
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 2488647397
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc330fc80fe3ccf3cc03c730c00c300cc3303f1
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 2498247397
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70cccf3030c00c000cc03330c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c0f300ccc333ccc3f3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1282255437
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fc83f2cfcbff203340f1c3c403c00c0c30c0f30cd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1288671437
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3340f233c7cf1033403103c4c3000c3030c0f30f1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3f3bfce303c00e0f38ff20fcb3f2ffcb3ce
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1304671437
noncomputable def c368tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc3f30c3c3c3000c303030c3330
noncomputable def c368tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f333c3cf303ccfc0ff0ffc0c3c
noncomputable def c368tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c368tlll c368tllr
noncomputable def c368tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4ffc33f3cfccff3ffc
noncomputable def c368tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc40f1ccc4f31fcc70f1
noncomputable def c368tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c368tlrl c368tlrr
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c368tll c368tlr
noncomputable def c368trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdcc34f0dfc370cd
noncomputable def c368trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2ff340f2c3cbcf2
noncomputable def c368trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c368trll c368trlr
noncomputable def c368trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380cec03830ecc3b0ce
noncomputable def c368trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fff38c0ff03ff0f
noncomputable def c368trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c368trrl c368trrr
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tlll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlll.values = true := by
  decide +kernel
theorem c368tllr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tllr.values = true := by
  decide +kernel
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c368tlll c368tllr (by decide +kernel) c368tlll_closed c368tllr_closed
theorem c368tlrl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlrl.values = true := by
  decide +kernel
theorem c368tlrr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlrr.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c368tlrl c368tlrr (by decide +kernel) c368tlrl_closed c368tlrr_closed
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trll.values = true := by
  decide +kernel
theorem c368trlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trlr.values = true := by
  decide +kernel
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c368trll c368trlr (by decide +kernel) c368trll_closed c368trlr_closed
theorem c368trrl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trrl.values = true := by
  decide +kernel
theorem c368trrr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trrr.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c368trrl c368trrr (by decide +kernel) c368trrl_closed c368trrr_closed
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 1282279437
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc800fc3370f1033703c00c0c3003c43f2
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1282295437
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f33cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccfcd00fc830cf303340ccd33cf000f1033c4c3cd
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1346311437
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80f100c0c30c0f30f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333cff2fcc83f2cfcbff2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 1538311437
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0cd0ccb33203c70f100c0c30c0f00cd
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30f00f333fff20fcb3f23fc8cc3
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1410319437
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80cdc3340f100c0c30c0f30f1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff03333f3033fcbff20c0cf03
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1538319437
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0cd0fcb3f203c70f100c0c30c0f00cd
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc30c00f333ff030c0f3033c0c0c3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1666319437
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f00c3cccfc330f0cf3c33ff00fcc03330cccc00c30000c33030cf0c33f30
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0cc0c03f200c0c3f0330f340ccd3333400f130cf0cf3c30334cfcd
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1858319437
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33c33cf333f0cffc0c03c03cc330f0000c3303000cc33cf0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3f030303c30cf33f3403f2033c4c0cd30f343303
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 2370319437
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c03c30cf0cf3ccf3c333f0000c33030cc3c33ff0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c33330fccc30cf33f3403f2303340ccd30f340333
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 2498319437
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3c30cf00f3c300f03ff0cffc0033c0cfc03cf0cf3c030f0000c33030cc3c333f0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0c33c0ccf00fcc3f33033cc0ff30cccccfcd00fc8c3cd3033403cd03f340f33
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1282335437
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0f00f1c3c703c00c0c30f0c0c3c
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff2333f3f233f7cfd0fc8ff2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1343143437
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40f1c3c7c3dc3f0c3c03f3c3000c0c30c0f3c31
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff233fb3f2f3f43f23fcbcfe
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1288751437
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cf233c7cf103f703103c4c3000c3030c0f30f1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3f3bfcef03cc0e0f38ff20fcb3f2ffcb3ce
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1311151437
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc0e3fcbff2003c3f203f70fd03c403030c303cc3c73f2
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1343151437
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703c00c0c3000f00f1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc3ecfc8ff2ffc80cf
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1288759437
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdc0f00f100c303030c30f1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ffce303cccf0f3b3cecfc8ff2ffc8fce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1304759437
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7700036a53b9a000eea4000000328100010bc8a0400056f228101dc00012300775e17ac800000000600ee48000180735400006000775eb7ac8
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c2f2717000f5bc9c5c07700778363b9a000143c003800371700017914e080005e1791e000f0bd6ee4003d6f5bb900000194e080005eb791e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955190201) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5bde1700ef5bd617ad6f285e43bc00018000), (unpackWindows 4 3 5 0x1dc77340038000), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955190201) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1320759437
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c40fdc3f40f1c3c4c3000c3030c0f0cf1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1282375437
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f00ff00ffc33ff0fc0c033f0000c330303c0c333f0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f0fc00ff0c3fc0c3f330fc3c0f3f03c303f0f0fc
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f103fc4c0fdcfff0fffc3cff3f3fc33ff3fffc
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf03fc830cf0cf3ccffd3c3f7f0fd03ff403f2
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1282391437
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff20fcb3f2ffcb0f103f703c00c0c3003c70fd
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1346399437
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4c3c03f3c3000c0c30c0f30fc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3c33f0fff2cfc8ff20f0ffc3
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1410399437
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f100c0c30c0f30f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ffc3333f3c33fcbff20f0cfc3
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1538399437
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0f00f100c0c3000f30f1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cfc3ffc83c3cf0ffc3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1666399437
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf33ff0300f00f3c0cfc333f0000c3303003cc03ff0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0fc30ff0c30cf33ff403f2033c4c0fd03ff433c3
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1858399437
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x328101dc01ad350009006bae04b18000e2b0ee480038ac7258000e2b18c600038ac4b220001230077000048c72620001231314800018000000000600ee48000180645200006018c8800048c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x631801ad91c0038d7575f725801ad91c003806bc3b3b9201ad91d2c6006b647000e000dc5c00000653820000badce098c880035a57262000d6952c880035a5000035d6f240000d7891f
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943832997) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aea01ac0018000), (unpackWindows 10 3 5 0x18c8a591726203b98c6258c725877240038000), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943832997) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1986399437
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd03c4cfcf3f30f103f0c3cf0f3c3000c0c30c0f30fc
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 2050399437
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4c3c03f3c3000c0c30c0f30fc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 2178399437
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f100c0c30c0f30f1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f33fcbff20fccff3
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 2306399437
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fc3c3f300fcfc0f000fc303f0c03c0c0f0f030000c33030fc0c3303c
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcf3ff03ffccfff00ffcc3ff0f3fc0cff333fcfcff0cffc
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc833f300fcb03f230fcb30fd3c3f7c0fdc03c4c0fd0c3f7f0fd
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cff0f3c33cfccf3c03cfc0f3c30cf3cfcff3f3cc33cc3cf
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2370399437
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x783735ba473a60001632ee9800058c9de60001632f35800018000000000600f05800018074d60000600078000058c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19aa4a06179806dbe40000000ca06f3b80039b4bb9c000e6d217700039b49ddc000e6d0f0b8db99d4
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153953716) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdcd520c000006538200015494e0a17980036ad01e0000dab5ce980036adbba6000dab677980036ad
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbcee01b5d3e777006d74f3c2e01b5d3eee7006d74f000f9aa605c003806dcc3739c01b5d3e177006d74f
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538455) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14391965) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6dcb73500db9aa40018000), (unpackWindows 13 3 5 0x5e773c2f3bce179ddd373a603c277742eebb9ce7380038000), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153953716) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538455) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14391965) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2498399437
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c399tll c399tlr
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfffccccf0f3f3f3ffc83f3cfc8cfdf3f43f23fc8ff3
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1285447457
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf0338ff2ffcb0ce0fc80f1c3c703c00c003c30c73f2
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1355847457
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c403230c40f100c3030c0f30f1
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff38c03c3383ceffc800e033b3ce
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1419847457
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc803233c7cf133c8c3103c703c00c3030c0c70f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033f3bfcef03f0ce0f3800e3fcbff2033b3ce
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1483847457
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8032c0c80f100c303c30c70f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c0ce3fcbff2003b0ce
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1547847457
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfc80f100c303c30c70f1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c00300380cec33b003
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1675847457
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f100c8c3100c003cc0f00f1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c0ce3fcbff2003b0ce
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1803847457
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c303c30c70f1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c0ceffc800ec03b0ce
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1867847457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfc80f100c303c30c70f1
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc0300380cec33800f
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 2059847457
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80320fcb3f2f0c40f100c303c30c70f1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff338c33333f0ce003b00e0338cce
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 2123847457
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cbc320fc80f100c303c30c70f1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f0ceffc800e0338c33
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 2187847457
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c303c30c70f1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f0ceffc800e0338c33
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 2443847457
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c0ceffc800ec33b3f200c83f203c4030c0f0c31c3c4ff2
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 2507847457
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c40320fc8c3100c003cc0f00f1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333f0ceffc800e0338c33
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1295047457
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc33bff2033800fcfcb0f10fc8c3100c303c03c4ff2
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1301471457
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f31003c73c3133cf33031cccc4c03c330f03330000c00c300fcc0c33c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33cc3ce30338ccce33f3803f200c3b3ff1cf3c733f1033340f0e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1301551457
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1cc3c4333133cf330310fcc4c03c030f03330000c003300fcc0c33c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33cc3ce303380cce33f3803f20cc3b3ff1cf3c733f1033f43f0e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1301559457
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c730f133cf0c03c30cf3303130fc0c0f0333c00f30000c033300fcc0cff0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0cc3c0fce33f383f0f303380cfd00fc83ff10cfc733f1cffc4c3ce
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 1304647457
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f10fcc400f10ccc7303100cc40f3130cf0cff0300f0ccf0000c0c0f030fc0cf3c
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0fc3c30cf33f38c3ce03f38330f303380cf200fc83ff10cfc733f1cffc40cce
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1371847457
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc80f100c303c30c70f1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333c0cecfc8ff2ffcb0ce
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1499847457
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332cccb0f1c0c8c3100c303c03c4c32
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff00ccc3f30c0cec33bff2cfc8ff2c038c03
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1563847457
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3323ccbf3203c70f100c303c30c4332
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30f00f333f0ce3fcbff20338cc3
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1691847457
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31003c4cf3c0fcf3303100cf0333c000c0c03c030f00f3c
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3200cc83ff1cffc4fff10cfc733f13c3c43cf13f3c4f3f1
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce0ff3803ce0cf380fce03c38c0ce03cc83f3200fc80cce
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3fc33ff0c30cf3f30c33c30c30cf0c30f30cf3c3
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1819847457
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc73031cf0c4c33c000c0c03c330f0cf3c
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc800320cccb33f1003c730f1cf3c73ff1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c422tll c422tlr
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cffc30c33cfcc30f00cf0c33cf0ccfce33338c3ce0fc38000e03038330e303383003
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 2139847457
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc83f2cccbc320cc8f32c0cb0f100c8c3100c303c03c4c32
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33ccc33f0cfcf30338c0ef03800e3fcbff2c03b0ce
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 2203847457
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1d800154980003a5271e00012949c780004a4e38200000194e0800049ce38200015939c78f788003ab18b120000a0400000032818c5800012300000000180bc580000600076000048c3b120000a063788003ab1
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ca529463c62e94a51a318ba52946000ee94a518f18c9d29468c63274a518078ba52946000f274a518f18d64e9468c63593a51a31880aabb2000e02aaec8f1880aabb201e3593a518078c9d2946
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411087287590) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ca528bb000f593a2ec003ba528bb01ee00162ae3788000617000e000d85e31b80058ab8c623ac9d780038eb275e3c623ac9d7807b80759463c63294a51a318ca529468c6e01d6518f788000617
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231880036573c6201d632e31880758cb3c63294a32e318ba528cb01e3294a32e318ca528cb01e2e94a32cf18c9d28cb8c63274a32e318d64e8cb8c623aca2ecf18d64e8cb01e3274a32cf18ba528cb
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32361883835) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32424405318) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x751d652949d2949d2ac9c00140018000), (unpackWindows 11 3 5 0x118dc07bc6f13de318c4f1880f18c5803b00038000), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411087287590) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32361883835) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32424405318) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 2459847457
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33380f0e303383f320ccc80f3200fc80c32ccfc73ff1cc0c40030300f0cf3c003c40332
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3ffcc30cf3cfccfcf30cfcc3ff33c3cc3f330c3cccfce0cf380fce0ff383cf3
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1439047457
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f100c303c30c70f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff03333f303033b0ce0c0cf03
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1503047457
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcb30f1303c803f2cc0c400f1000c0c030300f030f1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f3f03cc03c30cfccc0c0f0300f38c3ce0cc0c3f03
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1567047457
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b3f23fcbff203c70f100c303c30c43f2
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc30c00f333ff030c0f3033c0c0c3
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1695047457
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc400f1cccc73c310ccc43f3133cf0cc3c30cf0c03c000c00c30030f33031
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0cc0ccfce00c0c3f0333338c0ce0333b3ff1cf3c733f100fc8c3ce
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1823047457
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc73ff1cc3c73f31003c73cf1cf0c4cf3ccc0c4cc3c000c0c03c30cf33331
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0cc0c30030f00c3f0333f38ccce30f380c0e00fc8000e303380003
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1887047457
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1cf3c73031003c730f1300f0c33c000c0033003cc0cf3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3f030303c30cf30f38cfcecffc403f2303383303
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 2463047457
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10cfc733f1cc3c73031003c73cf130cf0cff0300f0ccf0000c0c0f030fc0cf3c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0fc3c30cf0fccc333303ccc330f33f38c3ce03f38c0ce033c803f2033380333
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 2527047457
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10cfc733f10f3c430f1cc3c73cf1cc0c40f3c33cf0033c000c0c03c30cf000f1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0c33c0ccf00fcc3f33033cc0ff30cccc0fce33f3803ce00fc8c0ce30f380f33
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1317447457
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c40f1c3c7c3c00c303c30f0c31
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f0fe3fcbff203f8cfe
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1387847457
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3c7c32cfc80f1c3c703c00c303030c4cf1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef00fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1451847457
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cbcf1f0cbcf2c3c4c3103c703c00c3030c0c4cf1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00cffefffbc0f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1515847457
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c303c30c70f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1579847457
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c303c30c70f1
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c00330f80fec3fb003
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1707847457
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f1c3c7c32f0f0c3100c303c30f3c31
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcfef00cccf03fb0feffc8c3ef0f8cfe
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1835847457
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fc80f100c303c30c70f1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c0feffc8c3ef0fb0fe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1899847457
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ecfcbc320fc8ff233c40f1c3c703c00c303030c7cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffffbc03f03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2091847457
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc320fcb3f2f0c40f100c303c30c70f1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3fbc33333f0fe30fbc3e03f8cfe
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 2155847457
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 2219847457
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 2475847457
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c303c30c70f1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3fbc33333f0fe30fbc3e03f8cfe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 2539847457
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1327047457
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f230c40f100c3030c0f30f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe303cccf0ffb3feffc80fec3f8ffe
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
