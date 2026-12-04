import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3970M : Machine 4 := unpackMachine4 15413543397
noncomputable def c3970tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca04ef480002816e5a0000a05396f57d8646e5b35f6190ef4f57d8646e5bd5f6190ef4cd7d8644e5a02ce191b9680b3864000e02cf4f00000000180000135f4600000757d180000fd5f74f1396cd7d864
noncomputable def c3970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bebd5f570539acd7d5c16e6b35f5705b9a80b35c1cb73d5f5ab539a80b35c13beb35f57072dccd7d6adcb7202cdab5e9ccd7d6adcb720001a54077800048d01df35f5234077f57d48d7a7202cdab5e9cf57d6ad
noncomputable def c3970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49951361) c3970tll c3970tlr
noncomputable def c3970trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcb7200166d8000746538201de0016699b96afabcf53bd2beaf3d5396afabcf500000194e09396966bcf5002fd5f57a4ef4966bcf5002e02cd7a5b9af57d5c14e5a0017335b968005ccd002f35f57a5b96966bcf5
noncomputable def c3970trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32dcafb0ab7cb7259c2adde9cafb0ab701debec2a9c000167ab9f0000beeae7de9c9670ab7000e000de5c000166bede0000beafb79e9cafabed6cb7259afb58077afabed6cb72beafb58003afa3797
noncomputable def c3970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103617961686) c3970trl c3970trr
noncomputable def c3970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347266532801) c3970tl c3970tr
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x757d9afa02cd7d5966b000abe8c0018000), (unpackWindows 8 3 5 0xcb72f4e4077b72d4e5a77a40038000), c3970t⟩
theorem c3970tll_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tll.values = true := by
  decide +kernel
theorem c3970tlr_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tlr.values = true := by
  decide +kernel
theorem c3970tl_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49951361) c3970tll c3970tlr (by decide +kernel) c3970tll_closed c3970tlr_closed
theorem c3970trl_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970trl.values = true := by
  decide +kernel
theorem c3970trr_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970trr.values = true := by
  decide +kernel
theorem c3970tr_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103617961686) c3970trl c3970trr (by decide +kernel) c3970trl_closed c3970trr_closed
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347266532801) c3970tl c3970tr (by decide +kernel) c3970tl_closed c3970tr_closed
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 15413543597
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4f03dfc0f4f0fdfcff3f031000c033fc3cff000f1
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff3c3fbf0fe3cff7f3fd00fc830ff
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 15423143217
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff33fbcfe0ffccfdf3f40f100c3c31f0f43f2
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 15432751217
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc3203f703df0f70fd33c40f1c3c703100c3030f0c7cf1
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffff3b3ce3f3bc03f338c0e3338ff20fcb3f2ffc83ce
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 15435951217
noncomputable def c3974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cbc320fc8cf1f3c40f100c3030c3c7c3d
noncomputable def c3974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce300fc030f3b3ce00380cec338fce
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3974t⟩
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tl.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tr.values = true := by
  decide +kernel
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 15439151217
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8c3df0f7c32c3c4cf100c303003c7cf1
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf3bc03
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 15448751217
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3dffcf7f03d03cf43f3d3c3c7f0f1000c3c030003c4f03d
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3cefc00c30fffcfc833ce00fc833f23cfc8f3ce
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 15455151217
noncomputable def c3977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f7ffdffc43f13fc7c3d33c7c3103c40f000c30300fc3cf1
noncomputable def c3977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffcfccff0cfcc3ff0fcf3ff00cfceff3bccef038cce0f38303
noncomputable def c3977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3977tl c3977tr
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3977t⟩
theorem c3977tl_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977tl.values = true := by
  decide +kernel
theorem c3977tr_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977tr.values = true := by
  decide +kernel
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3977tl c3977tr (by decide +kernel) c3977tl_closed c3977tr_closed
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 15464751217
noncomputable def c3978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c3978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c3978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3978tl c3978tr
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3978t⟩
theorem c3978tl_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tl.values = true := by
  decide +kernel
theorem c3978tr_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tr.values = true := by
  decide +kernel
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3978tl c3978tr (by decide +kernel) c3978tl_closed c3978tr_closed
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 15467951217
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f0f7c3233c4030c0c00f1f3c7c3e
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 15471151217
noncomputable def c3980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc03f0cbcf1f0f40f100c303033c43f2
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3980t⟩
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  decide +kernel
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 15480751217
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd33c7cf100c303003c43f1
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc0333fbcfef0c83f2f0f83fe
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 15483951217
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff4cf100c303003c7cf1
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc0333fc3fef0f8cfef3f8ffe
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 15487151217
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03efc0c803f23cff7f0fd0cff7f3fdfc0f7f0f13c0f400f1000c3c0303c3c4f0fd
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff0030c3fcf3fefc3f833fefcffbf0ff
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 15554351217
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cff2ffcbc030fcb032f0cb0f100c00f1f0f73f2
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 15618351217
noncomputable def c3985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00fff2000fc03cfcbc320fcb0f100c00f1f0f4ff2
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3985t⟩
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  decide +kernel
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 15746351277
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c70f1f0f4c0c00c000cc033c0c
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcff2f0c83f2cfcbff2
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 15746351337
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc320fcbc03f0300f100c000c3033c3d
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 15746351357
noncomputable def c3988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff30cbc320fc803d30f7c0c00c0c0c03c7c3d
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  decide +kernel
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 15746351477
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00c0f100c0c3cf0f3c3d
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 15746351497
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00c0f100c0c3cf0f3c3d
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 15746351597
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc0303fcc3df0f7c3c00c0c3c03c7c32
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 15810351217
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f00fc3d00c00f130f7c32
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 15909551217
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff0fc8c3ef0f8cfdf3f40f100c3c30f0f7c32
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 16072751217
noncomputable def c3994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f0f4cfdf3f40f1c3c703100c3c30f0c703d
noncomputable def c3994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff33bc33f0ffff2f03b3f2f3c83f23fc8cce
noncomputable def c3994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3994tl c3994tr
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3994t⟩
theorem c3994tl_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994tl.values = true := by
  decide +kernel
theorem c3994tr_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994tr.values = true := by
  decide +kernel
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3994tl c3994tr (by decide +kernel) c3994tl_closed c3994tr_closed
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 16075951217
noncomputable def c3995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0cb0f100c3c3003c7c3d
noncomputable def c3995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc0ecfc8ff2ffc8c33
noncomputable def c3995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3995tl c3995tr
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3995t⟩
theorem c3995tl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tl.values = true := by
  decide +kernel
theorem c3995tr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tr.values = true := by
  decide +kernel
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3995tl c3995tr (by decide +kernel) c3995tl_closed c3995tr_closed
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 16079151217
noncomputable def c3996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd03c70f100c0c30f0c3c3d
noncomputable def c3996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff033f0cccffffc8c0e0fcb3f23fcbc0e
noncomputable def c3996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3996tl c3996tr
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3996t⟩
theorem c3996tl_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996tl.values = true := by
  decide +kernel
theorem c3996tr_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996tr.values = true := by
  decide +kernel
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3996tl c3996tr (by decide +kernel) c3996tl_closed c3996tr_closed
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 16088751217
noncomputable def c3997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccfff0c83f2f03bc3d33f40f100c3c3030f7cfd
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3997t⟩
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  decide +kernel
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 16091951217
noncomputable def c3998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30cfc3330383f2003bc0e00c8cfdf3f40f100c3c30f0f7c32
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3998t⟩
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  decide +kernel
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 16095151217
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c83fdfff4cfdffc7c3df3f7cf103c4cf13fc0030f0c0cf0f0c4ff1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffcfccff0cfcc3ff0fcf3ff0ccfceff3bccef038cce0f38333
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 16101551217
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc3ef0f4cfd00c3c3003c7cfd
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 16104751217
noncomputable def c4001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4001t⟩
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  decide +kernel
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 16107951217
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc3ef0f4cfd00c3c3003c7cfd
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 16111151217
noncomputable def c4003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc3ef0f4cfd00c3c3003c7cfd
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4003t⟩
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  decide +kernel
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 16120751217
noncomputable def c4004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc3ef0f4cfd00c3c3003c7cfd
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4004t⟩
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  decide +kernel
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 16123951217
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f7ffdf0cbc3d00c3c3003c4cfd
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 16127151217
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc3ef0cccfdf3f40f100c3c30f0f7c32
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 16194351217
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc33f0f403003c7c32
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 16258351217
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc33f0f403003c7c32
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 16386351237
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3fc83f2cfcbff2f0f40f1c3c4ccc00c300cf333c32
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 16386351257
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcff20fcb3f2ffc8c32c0f7c3d03c40303333cccc3c7c32
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 16386351337
noncomputable def c4011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100016a0ca04f15d24fa34000e9a4ad10003be92b440001495a870078813492c000000006000004ad41803c560026870078c9f492c
noncomputable def c4011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8adafa49f6c0038003897000f6a0e25e2b6a6927db00014194e08f15d2566d201e32b51634f15800038200000194e0a2b38000483
noncomputable def c4011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473869) c4011tl c4011tr
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a56a49f40268fa49349524f00136a0c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c4011t⟩
theorem c4011tl_closed : every (GhostNGram.checkLocal c4011M c4011S 2) c4011tl.values = true := by
  decide +kernel
theorem c4011tr_closed : every (GhostNGram.checkLocal c4011M c4011S 2) c4011tr.values = true := by
  decide +kernel
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 2) c4011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473869) c4011tl c4011tr (by decide +kernel) c4011tl_closed c4011tr_closed
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 16386351457
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0cc0f100c0cfcf3f3c3d
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 16485551217
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc3ef0f4cfd00c3c3003c7cfd
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 16578351217
noncomputable def c4014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc3200c00f1f0f43f2
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  decide +kernel
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 15432759217
noncomputable def c4015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80fdc0f7c3dc3f70f133c7c3100c303003c7cf1
noncomputable def c4015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300fc0330ff3ce3f3bcceffc8cce0f3bfce
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4015t⟩
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tl.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tr.values = true := by
  decide +kernel
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 15435959217
noncomputable def c4016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbc3d00c83f2c3c4cf100c303003c7cf1
noncomputable def c4016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce300fc030f3b3ce00380cec338fce
noncomputable def c4016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4016tl c4016tr
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4016t⟩
theorem c4016tl_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016tl.values = true := by
  decide +kernel
theorem c4016tr_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016tr.values = true := by
  decide +kernel
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4016tl c4016tr (by decide +kernel) c4016tl_closed c4016tr_closed
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 15439159217
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c3df0f43f2c3c4cf100c303003c7cf1
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf3bc03
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 15455159217
noncomputable def c4018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2f3f7ffdffc43f13fc7c3d33c7c3103c40f000c30300fc3cf1
noncomputable def c4018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0ffc030c0cfcef3383ceff3833f
noncomputable def c4018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4018tl c4018tr
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4018t⟩
theorem c4018tl_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tl.values = true := by
  decide +kernel
theorem c4018tr_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tr.values = true := by
  decide +kernel
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4018tl c4018tr (by decide +kernel) c4018tl_closed c4018tr_closed
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 15464759217
noncomputable def c4019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c4019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcffe33fbcfe0ffbffe
noncomputable def c4019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4019tl c4019tr
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4019t⟩
theorem c4019tl_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tl.values = true := by
  decide +kernel
theorem c4019tr_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tr.values = true := by
  decide +kernel
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4019tl c4019tr (by decide +kernel) c4019tl_closed c4019tr_closed
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 15467959217
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f0f7c3233c4030c0c00f1f3c7c3e
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 15471159217
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00fcf1f0f40f100c303033c43f2
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 15480759217
noncomputable def c4022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f7cfd0ff4cf1f3c7c3100c303003c43f1
noncomputable def c4022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc03
noncomputable def c4022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4022tl c4022tr
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4022t⟩
theorem c4022tl_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022tl.values = true := by
  decide +kernel
theorem c4022tr_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022tr.values = true := by
  decide +kernel
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4022tl c4022tr (by decide +kernel) c4022tl_closed c4022tr_closed
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 15483959217
noncomputable def c4023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3df3f7ffd03c4cf100c3030f0c7cf1
noncomputable def c4023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc03f3f83fe3ffbc3f
noncomputable def c4023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4023tl c4023tr
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4023t⟩
theorem c4023tl_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tl.values = true := by
  decide +kernel
theorem c4023tr_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tr.values = true := by
  decide +kernel
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4023tl c4023tr (by decide +kernel) c4023tl_closed c4023tr_closed
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 15487159217
noncomputable def c4024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fd00fcbf03d0cff4f3fd3c3c7f0f1000c3c030003c4f03d
noncomputable def c4024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0c3fcf0ff3cffbf3fefc00ff0ff
noncomputable def c4024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4024tl c4024tr
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4024t⟩
theorem c4024tl_closed : every (GhostNGram.checkLocal c4024M c4024S 2) c4024tl.values = true := by
  decide +kernel
theorem c4024tr_closed : every (GhostNGram.checkLocal c4024M c4024S 2) c4024tr.values = true := by
  decide +kernel
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 2) c4024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4024tl c4024tr (by decide +kernel) c4024tl_closed c4024tr_closed
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 15554359217
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc033fcbff2f00f0320fcb0f100c00f1f0f73f2
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 15618359217
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff003ffc8003f00c3f2cfcb0f100c00f1f0f4ff2
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 15746359277
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c70f1f0f4c0c00c000cc033c0c
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffff20fcb3f23fc8c03
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 15746359337
noncomputable def c4028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f43f2f00fc0c00c000c30300f1
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4028t⟩
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  decide +kernel
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 15746359477
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00c0f100c0c3cf0f3c3d
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 15746359497
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f00c0f100c0c3cf0f3c3d
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 15746359597
noncomputable def c4031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f2f00c0ff03c4c3d00c0c3cf0f3c3d
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4031t⟩
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  decide +kernel
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 15810359217
noncomputable def c4032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc0330f403003c7c3d
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4032t⟩
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  decide +kernel
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 16072759217
noncomputable def c4033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d33f7cfd03c70f100c3c30f0c703d
noncomputable def c4033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffcce3fcbff23338c33
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4033t⟩
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tl.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tr.values = true := by
  decide +kernel
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 16075959217
noncomputable def c4034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f403203c70f100c3c30f0c7c3d
noncomputable def c4034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff333bcce3fcbff2c038c33
noncomputable def c4034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4034tl c4034tr
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4034t⟩
theorem c4034tl_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tl.values = true := by
  decide +kernel
theorem c4034tr_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tr.values = true := by
  decide +kernel
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4034tl c4034tr (by decide +kernel) c4034tl_closed c4034tr_closed
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 16079159217
noncomputable def c4035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc3d33f7cfdf0c40f100c3c3030c70f1
noncomputable def c4035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc03fc0ffc3f333bcceffc80cec33bc33
noncomputable def c4035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4035tl c4035tr
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4035t⟩
theorem c4035tl_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035tl.values = true := by
  decide +kernel
theorem c4035tr_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035tr.values = true := by
  decide +kernel
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4035tl c4035tr (by decide +kernel) c4035tl_closed c4035tr_closed
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 16091959217
noncomputable def c4036tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd6000f694fb69790bc15eda0000a04000000328101de000163407cc2fcac001f37bf2b0007c80bcac000000000601eb4800018001f25bf2b0007cf210af0
noncomputable def c4036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c848e0800043923823edb0bdefc4fb6def7bf100000194e08fb680b7bf13edbc85efc4003df95de5000f08577940039795de53eda0016fc4fb696f7bf1
noncomputable def c4036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079881829313) c4036tll c4036tlr
noncomputable def c4036trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe5bf21b8003c2fc86e01f77bdf8d8003f210e3e3bd602f21b807df217e3601f65bdf8d9ebd8005e3600010872478077979082e01f602df8d807dc2f7e36
noncomputable def c4036trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7dc2fc6d701f77bf1b5c07df2106d701f602f1b5c07d96fc6d7000e5e4332c003df90ccb3bd6000120debd800068f000e000de5c003c21cccb
noncomputable def c4036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039124590) c4036trl c4036trr
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100206878) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbdf90bf0b7e421c01797bde17b96f7e42e02defc81790e42000140018000), (unpackWindows 6 3 5 0x1ebd80fb01de77ac0038000), c4036t⟩
theorem c4036tll_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tll.values = true := by
  decide +kernel
theorem c4036tlr_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tlr.values = true := by
  decide +kernel
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079881829313) c4036tll c4036tlr (by decide +kernel) c4036tll_closed c4036tlr_closed
theorem c4036trl_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036trl.values = true := by
  decide +kernel
theorem c4036trr_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036trr.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039124590) c4036trl c4036trr (by decide +kernel) c4036trl_closed c4036trr_closed
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100206878) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 16095159217
noncomputable def c4037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f43fdf0f4ff1ffc4cfd33c7c3103c4cf000c3c303fc3cf1
noncomputable def c4037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff0ccffcef0cc3ce333bcce3f3bc3f
noncomputable def c4037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4037tl c4037tr
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4037t⟩
theorem c4037tl_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037tl.values = true := by
  decide +kernel
theorem c4037tr_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037tr.values = true := by
  decide +kernel
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4037tl c4037tr (by decide +kernel) c4037tl_closed c4037tr_closed
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 16104759217
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfe0fc8cfef0cfc3d33f7c3100c3c3003c7cfd
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 16107959217
noncomputable def c4039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  decide +kernel
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 16111159217
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfe0fc8cfef0cfc3d33f7c3100c3c3003c7cfd
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 16120759217
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40f100c3c30f0c7c3d
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfefff43f233fbc33
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 16123959217
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcfdfff43f203c7c3d00c3c30f0c4cfd
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 16127159217
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3ff3fbc3333fc3f233f7cfd03c4030f0c3c31f0f4cfe
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 16194359217
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc33f0f403003c7c32
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 16258359217
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccfff0f403003c43f2
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 16386359237
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fcbc33f0f40f1c3c4ccc00c300cf3303f2
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 16386359257
noncomputable def c4047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4ccc00c00ccc333ccc
noncomputable def c4047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffff20fcb3f23fc8c33
noncomputable def c4047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4047tl c4047tr
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4047t⟩
theorem c4047tl_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tl.values = true := by
  decide +kernel
theorem c4047tr_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tr.values = true := by
  decide +kernel
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4047tl c4047tr (by decide +kernel) c4047tl_closed c4047tr_closed
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 16386359337
noncomputable def c4048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f4f33d3ff3000f13c0f4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c4048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fffcf3fcfcffff3fcccfff3300fcbf033ff0cff0f3
noncomputable def c4048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c4048tl c4048tr
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4048t⟩
theorem c4048tl_closed : every (GhostNGram.checkLocal c4048M c4048S 2) c4048tl.values = true := by
  decide +kernel
theorem c4048tr_closed : every (GhostNGram.checkLocal c4048M c4048S 2) c4048tr.values = true := by
  decide +kernel
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 2) c4048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c4048tl c4048tr (by decide +kernel) c4048tl_closed c4048tr_closed
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 16386359457
noncomputable def c4049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc0f100c0cfcf3f3c3d
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4049t⟩
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  decide +kernel
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 16386359537
noncomputable def c4050tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b5f99e66d22b7a6799b47b5e99e66d22b7e6799b4000199e6a7007880099ac000000006000004f35180000099e6a70078e6799ac
noncomputable def c4050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66a3281000f3ccf311ed780099dc0000000ca05af6cf33cbc6bda04cf2f0f15cf33cbc5bdb3ccf2f00038133cc4
noncomputable def c4050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577999088828) c4050tll c4050tlr
noncomputable def c4050trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6bee000120c000006538200015194e08f1580004837b5e04cdb962b7cf336e501e33cd5635ed78000ba58ade04cdb95ed7cf336e5
noncomputable def c4050trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf15e6797d75bdb99e5f3daf6e6797cf3c5699e5f5d6f6a6797cf000f9a8e25d6f680097cf6bda0025f3daf6a6797cf
noncomputable def c4050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538583) c4050trl c4050trr
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473869) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66794cf33cd6799813300139a8c0018000), (unpackWindows 8 3 5 0x1e2f6be2b7b5ed5bda78ac0038000), c4050t⟩
theorem c4050tll_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tll.values = true := by
  decide +kernel
theorem c4050tlr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tlr.values = true := by
  decide +kernel
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577999088828) c4050tll c4050tlr (by decide +kernel) c4050tll_closed c4050tlr_closed
theorem c4050trl_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050trl.values = true := by
  decide +kernel
theorem c4050trr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050trr.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538583) c4050trl c4050trr (by decide +kernel) c4050trl_closed c4050trr_closed
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473869) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 16386359557
noncomputable def c4051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff43f2f0cfc3d0ff7cfc00c0cfc03c4ffd
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4051t⟩
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  decide +kernel
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 16578359217
noncomputable def c4052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfff0cccfff0f403003c43f2
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4052t⟩
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  decide +kernel
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 15362375237
noncomputable def c4053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcff20fcb3f2ffc80f1c3c4ccc00c300cf333c3d
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4053t⟩
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  decide +kernel
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 15362375257
noncomputable def c4054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c4054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f233ff3fdc3f7cfd0ff7ffd
noncomputable def c4054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4054tl c4054tr
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054tl_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tl.values = true := by
  decide +kernel
theorem c4054tr_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tr.values = true := by
  decide +kernel
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4054tl c4054tr (by decide +kernel) c4054tl_closed c4054tr_closed
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 15365575277
noncomputable def c4055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2c03b0f1f0f7ccc00c0ccc03c43f2
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4055t⟩
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  decide +kernel
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 15381575277
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40f10fc7c3d0fc0ccc00c0c303cc0fcc
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc33b3ce33ff00ef3f7ffd0fcb30e
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 15397575277
noncomputable def c4057tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2705ddb76c03e2776ddb0170580776c09c1601ddb01705ddb76c0000176d46000038009c3c0000000060170580001803e260000600003b6a9c3c
noncomputable def c4057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06705b6ed85c000e01ddb80003ddb76e05c163bb61727058eed85c3e26dbb6151705800385c9c16000e171705b6ed85c
noncomputable def c4057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1067717679188) c4057tll c4057tlr
noncomputable def c4057trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c0003bcd01f0dbb6f371380eedbad82e0dbb6eb713836edbad0000dbb6a760b80003bad01de0001234077ddb548d00003bb6a760b80eedbad
noncomputable def c4057trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeda8de5e0b85db75b6c4e176dd6d8003800379701f176d669a0b800775b600015194e0a0b8000058e01f0000269b13800775b6
noncomputable def c4057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4057trl c4057trr
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57291393) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e01deedab6ed1ddada8c0018000), (unpackWindows 8 3 5 0x1f07c4f13841709c16b82c0038000), c4057t⟩
theorem c4057tll_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057tll.values = true := by
  decide +kernel
theorem c4057tlr_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057tlr.values = true := by
  decide +kernel
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1067717679188) c4057tll c4057tlr (by decide +kernel) c4057tll_closed c4057tlr_closed
theorem c4057trl_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057trl.values = true := by
  decide +kernel
theorem c4057trr_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057trr.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4057trl c4057trr (by decide +kernel) c4057trl_closed c4057trr_closed
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 2) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57291393) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 15381575297
noncomputable def c4058tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1f9c2efc9e5400016defc9e5401f9c017c9e5400007defc9e44000efdefc9e44000162efc9e54000072efc9e440000700009e4400007f2f29e4400000df9791800000000000180000002f97918000000df979b1c000ef2efc9e44
noncomputable def c4058tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1f9500000281000000000328100016def7e5f000007def7e5f0000efdef7e5f001f9cdef7e5f0000162ef7e5f0000072ef7e5f0000ef2ef7e5f000007000be5f0000fc2f973e54000fcdf973e5401f9c0177e5f001f9c2ef7e5f0
noncomputable def c4058tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34758616456788) c4058tlll c4058tllr
noncomputable def c4058tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2d52ef7e4ad3f3952ef7e4ad000f12ef7e4ad002d50177e4ad3f3950177e4ad01df12ef7e4ad000f10177e4ad00000defcbc9d3f395000be4ad000f1df97948d000f10000048d000f12f97948d00000017cbc9d01df10177e4ad
noncomputable def c4058tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1f95000bbdf93bf95000bbdf9000fcdefcb6f101f95defcb9e5000fc2efcb6f1e739500005df900000defcb6d901f95017cb9e53f395def7e4ad01df1def7e4ad002d5def7e4ad00007defcbcbd01f952efcb9e5
noncomputable def c4058tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1038827906221) c4058tlrl c4058tlrr
noncomputable def c4058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4075958913) c4058tll c4058tlr
noncomputable def c4058trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xe7395def7bdf900000000653823bf95def7bdf9e73952ef7bdf901f95def7bdf905b95def7bdf93bf952ef7bdf9e73950177bdf901f952ef7bdf93bf950177bdf9e7395000bbdf901f950177bdf905b950177bdf905b952ef7bdf9
noncomputable def c4058trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1dfcdef7bf56002dcdef7bf563f39c2ef7bf5601dfc2ef7bf56002dc2ef7bf56000fcdef7bf563f39c0177bf5601dfc0177bf56002dc0177bf563f39c000bbf5600000df96d382000fc00005f56000fc0177bf56000fc2ef7bf56
noncomputable def c4058trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1581667202) c4058trll c4058trlr
noncomputable def c4058trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1dfc2ef7eaa7002dc2ef7eaa73f39c0177eaa701dfc0177eaa7002dc0177eaa7000fc2ef7eaa73f39c000beaa7000fc2f979aa7000fcdf979aa700007f2f2389700007df96d7f20000700003897000fc00000aa7000fc0177eaa7
noncomputable def c4058trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x162efcbae700016defcbae701f9c2efcbacf000efdefcb8b701f9c017cbacf01f9cdefcbacf000072efcb8b7000ef2efcb8b7002dcdef7eaa7000fcdef7eaa701dfcdef7eaa73f39cdef7eaa700007defcb8b7
noncomputable def c4058trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1112277058579111) c4058trrl c4058trrr
noncomputable def c4058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1112280011358038) c4058trl c4058trr
noncomputable def c4058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 100695509024249) c4058tl c4058tr
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 5 0xdef7e2ef7e0177e000bedef7b2ef7b0177b000bbdf9792f979defcb2efcb017cb00005f2f230000300000), (unpackWindows 9 4 5 0x3f39c01f9c002dc01dfc000fc00016000ef0000700000), c4058t⟩
theorem c4058tlll_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tlll.values = true := by
  decide +kernel
theorem c4058tllr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tllr.values = true := by
  decide +kernel
theorem c4058tll_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34758616456788) c4058tlll c4058tllr (by decide +kernel) c4058tlll_closed c4058tllr_closed
theorem c4058tlrl_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tlrl.values = true := by
  decide +kernel
theorem c4058tlrr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tlrr.values = true := by
  decide +kernel
theorem c4058tlr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1038827906221) c4058tlrl c4058tlrr (by decide +kernel) c4058tlrl_closed c4058tlrr_closed
theorem c4058tl_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4075958913) c4058tll c4058tlr (by decide +kernel) c4058tll_closed c4058tlr_closed
theorem c4058trll_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trll.values = true := by
  decide +kernel
theorem c4058trlr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trlr.values = true := by
  decide +kernel
theorem c4058trl_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1581667202) c4058trll c4058trlr (by decide +kernel) c4058trll_closed c4058trlr_closed
theorem c4058trrl_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trrl.values = true := by
  decide +kernel
theorem c4058trrr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trrr.values = true := by
  decide +kernel
theorem c4058trr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1112277058579111) c4058trrl c4058trrr (by decide +kernel) c4058trrl_closed c4058trrr_closed
theorem c4058tr_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1112280011358038) c4058trl c4058trr (by decide +kernel) c4058trl_closed c4058trr_closed
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 3) c4058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 100695509024249) c4058tl c4058tr (by decide +kernel) c4058tl_closed c4058tr_closed
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 15362375337
noncomputable def c4059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fff3d0fc80f100c030c3333c3d
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4059t⟩
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  decide +kernel
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 15362375357
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffff7f3df3f43f2f0f40f10fc4ccc00c00f03f3033d
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 15365575377
noncomputable def c4061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff430e0fc4fcc03c43f000c00f03333c3d
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  decide +kernel
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 15368775377
noncomputable def c4062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc830e03c40303333c3d
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4062t⟩
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  decide +kernel
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 15381575377
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20c3bc3d00c0ccc03c7f3d
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 15384775377
noncomputable def c4064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d03c7cf10fc4031f0c4ccc00c00f03f33f31
noncomputable def c4064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3f38c3f3cfc3f20c3bffdfcf7cfd03c8cce
noncomputable def c4064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4064tl c4064tr
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4064t⟩
theorem c4064tl_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tl.values = true := by
  decide +kernel
theorem c4064tr_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tr.values = true := by
  decide +kernel
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4064tl c4064tr (by decide +kernel) c4064tl_closed c4064tr_closed
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 15397575377
noncomputable def c4065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33e33ffffdf3f43fd0fc83f13f300f13fc003033c03f03333c3d
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4065t⟩
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  decide +kernel
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 15413575377
noncomputable def c4066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff433ef0f40f10fc4ccc00c00f03f33f3d
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4066t⟩
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  decide +kernel
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 15416775377
noncomputable def c4067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20cfbc3d00c0ccc03c7f3d
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4067t⟩
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  decide +kernel
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 15419975377
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3df3f7cf1ffc7c3df0c7f3100c0ccc3f300f1
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33f83fe03c83f20cf8ffe
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 15368775397
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c43f13fc4fcc00c03f033300f1
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fc3f2f3f43fdfff43ce
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 15381575397
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fc3f2f3f7ffd0f3bc3d33c4ff13f300300cc0ccc03c7f3d
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 15384775397
noncomputable def c4071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc7c3d0fc4cf1f3c4ff1fcc7c310cc4ccc00c00f03f300f1
noncomputable def c4071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33f3f38c3f3cfc3f2333bffdfcf7cfd03c83ce
noncomputable def c4071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4071tl c4071tr
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4071t⟩
theorem c4071tl_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tl.values = true := by
  decide +kernel
theorem c4071tr_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tr.values = true := by
  decide +kernel
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4071tl c4071tr (by decide +kernel) c4071tl_closed c4071tr_closed
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 15397575397
noncomputable def c4072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fe0cfccf100c0ccc03c7c3d
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4072t⟩
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  decide +kernel
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 15407175397
noncomputable def c4073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fe0cfccf100c0ccc03c7c3d
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4073t⟩
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  decide +kernel
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 15413575397
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fc3f2f3f7ffd0ff8ff133c43f13f300300fc0ccc03c7c3d
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 15416775397
noncomputable def c4075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cfccff0fcbcfdfff43fe3fc4cf10fc4fcc00c0ccc03c7c3d
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4075t⟩
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  decide +kernel
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 15419975397
noncomputable def c4076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ffbffd0fc833ff0f4cf13fc4fcc00c0ccc03c7cfd
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  decide +kernel
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 15362375437
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8cff33f40f1f0f7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 15362375457
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfc8cff03c403033f3c3d
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 15365575477
noncomputable def c4079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c4079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfce303bc0ecfc8ff2ffc83ce
noncomputable def c4079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4079tl c4079tr
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4079t⟩
theorem c4079tl_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tl.values = true := by
  decide +kernel
theorem c4079tr_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tr.values = true := by
  decide +kernel
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4079tl c4079tr (by decide +kernel) c4079tl_closed c4079tr_closed
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 15423175477
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 15423175497
noncomputable def c4081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c4081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c4081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4081tl c4081tr
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4081t⟩
theorem c4081tl_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tl.values = true := by
  decide +kernel
theorem c4081tr_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tr.values = true := by
  decide +kernel
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4081tl c4081tr (by decide +kernel) c4081tl_closed c4081tr_closed
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 15362375537
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffdf0f7cfd0fc8ffc03c4cfc00c03f00ff03f1
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 15362375557
noncomputable def c4083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffdf3f43fd0fc80f10fc4cfc00c03f03ff3c3d
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  decide +kernel
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 15426375597
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f23ff7ffd0f0ccfd03c7c3d0ff003003f0cfc3ff3cfd
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 15490375597
noncomputable def c4085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f1f0f43fc00c03f033f0ffc
noncomputable def c4085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0fffffdf3f43fd3ff43f2
noncomputable def c4085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4085tl c4085tr
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085tl_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tl.values = true := by
  decide +kernel
theorem c4085tr_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tr.values = true := by
  decide +kernel
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4085tl c4085tr (by decide +kernel) c4085tl_closed c4085tr_closed
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 15618375597
noncomputable def c4086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3df0f43fc00c00fc33f0ffc
noncomputable def c4086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c33ff7ffd0fc80ff
noncomputable def c4086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4086tl c4086tr
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086tl_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tl.values = true := by
  decide +kernel
theorem c4086tr_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tr.values = true := by
  decide +kernel
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4086tl c4086tr (by decide +kernel) c4086tl_closed c4086tr_closed
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 15746375597
noncomputable def c4087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf40f1f0f43fc00c033033f0ffc
noncomputable def c4087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2f3f4ffdfff43c3
noncomputable def c4087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4087tl c4087tr
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087tl_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tl.values = true := by
  decide +kernel
theorem c4087tr_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tr.values = true := by
  decide +kernel
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4087tl c4087tr (by decide +kernel) c4087tl_closed c4087tr_closed
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 15938375597
noncomputable def c4088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f7f3d33f4ffc00c0cfc0ff00f1
noncomputable def c4088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc303fff43f2000c3c3
noncomputable def c4088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4088tl c4088tr
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088tl_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088tl.values = true := by
  decide +kernel
theorem c4088tr_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088tr.values = true := by
  decide +kernel
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4088tl c4088tr (by decide +kernel) c4088tl_closed c4088tr_closed
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 16066375597
noncomputable def c4089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4089t⟩
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  decide +kernel
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 16130375597
noncomputable def c4090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  decide +kernel
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 16258375597
noncomputable def c4091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4091t⟩
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  decide +kernel
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 16386375597
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43fc00c03f033f0ffc
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2f3f4ffdfff43f3
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 16450375597
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f23ff7ffd0fcccfd0fc7c3d3ff003033f03fc03c7cfd
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 16514375597
noncomputable def c4094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  decide +kernel
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 16578375597
noncomputable def c4095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  decide +kernel
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 15362383217
noncomputable def c4096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ff7ffd0fc8cfdf3f43f100c00f1f0f43fd
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  decide +kernel
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 15435991217
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff200c83f2cfc8cf1f3c40f100c3030c3c7c3d
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300fcce0f3b0cec0380ce333b3ce
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 16075991217
noncomputable def c4098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff200c83f2cfcbc3d33f40f100c3c30c3c7cfd
noncomputable def c4098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c4098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4098tl c4098tr
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4098t⟩
theorem c4098tl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tl.values = true := by
  decide +kernel
theorem c4098tr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tr.values = true := by
  decide +kernel
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4098tl c4098tr (by decide +kernel) c4098tl_closed c4098tr_closed
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 15381591277
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f23338c3f03c7c3d00c030cf0c40f2
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 15381591477
noncomputable def c4100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff333bcf20fcbccef0f7c3103c4f3c00c033cfcf0cf2
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4100t⟩
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  decide +kernel
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 15775191217
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fcfce33383ce0c0fffdfcf7cfd3fc403003c4cf1f0f43f2
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 16415191217
noncomputable def c4102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3fc7c3dfcf4cf100c00f003c43f1
noncomputable def c4102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fcfce0fc8cce0f38333
noncomputable def c4102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4102tl c4102tr
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102tl_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tl.values = true := by
  decide +kernel
theorem c4102tr_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tr.values = true := by
  decide +kernel
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4102tl c4102tr (by decide +kernel) c4102tl_closed c4102tr_closed
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 15467991217
noncomputable def c4103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f0f7c3233c4030c0c00f1f3c7c3e
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4103t⟩
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  decide +kernel
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 16107991217
noncomputable def c4104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef0cc3fe33fbcfe3ff83f2f3f7c32f0f4030f0c00f133f7c3e
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4104t⟩
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  decide +kernel
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 15807191217
noncomputable def c4105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3d00c033003c7f3d
noncomputable def c4105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc8cfe0ff83c3
noncomputable def c4105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4105tl c4105tr
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105tl_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tl.values = true := by
  decide +kernel
theorem c4105tr_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tr.values = true := by
  decide +kernel
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4105tl c4105tr (by decide +kernel) c4105tl_closed c4105tr_closed
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 16447191217
noncomputable def c4106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f43f100c03f003c7c3d
noncomputable def c4106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc8cfe0ff83f3
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4106t⟩
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tl.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tr.values = true := by
  decide +kernel
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 15362399217
noncomputable def c4107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f233fc03003c7c3d
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  decide +kernel
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 16645447237
noncomputable def c4108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf103330cc00c303000300f1
noncomputable def c4108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4108tl c4108tr
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4108t⟩
theorem c4108tl_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tl.values = true := by
  decide +kernel
theorem c4108tr_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tr.values = true := by
  decide +kernel
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4108tl c4108tr (by decide +kernel) c4108tl_closed c4108tr_closed
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 16645455257
noncomputable def c4109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c400dc3300f100c303003330f1
noncomputable def c4109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4109tl c4109tr
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4109t⟩
theorem c4109tl_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tl.values = true := by
  decide +kernel
theorem c4109tr_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tr.values = true := by
  decide +kernel
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4109tl c4109tr (by decide +kernel) c4109tl_closed c4109tr_closed
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
