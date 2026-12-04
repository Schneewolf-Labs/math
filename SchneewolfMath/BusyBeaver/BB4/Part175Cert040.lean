import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3188M : Machine 4 := unpackMachine4 20515341297
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10c3f4f3cc3ff3000f13cfc0fff0000c0f0303c3c0f0cc
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff0c0f833fe0cff40ffd0fff43ffe
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 2) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 2) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 2) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 21795341297
noncomputable def c3189tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaeedab5d5000000032810162dab5d522bb8ead754baee3ab5d522bbb6ad754baee000dd5005880037548aee000dd522bb8000180000000006000538000180baee00006000588ead754
noncomputable def c3189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22bb80095b9baee00256e6ebbd5b56ad016356d5ab62bbd5b56ad016200256e405880756ad8aee01d5ab400055b56950000dab4a040000075695000a000ea76ebb80756ad
noncomputable def c3189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15389313) c3189tll c3189tlr
noncomputable def c3189trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5dd6dab6b74002800038e5dd63ab6b757758003add2c563ab6b74b15b6adadd000adab6b16ebbb6b35b9000a3ab6b14058b6b35b98aee3acd6e6ebb8eb35b98aeedacd6e4b158003add
noncomputable def c3189trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1755b59b75ddd56d66dcb1700759b72c5c000123d777000048f5ddc01d66dd7758075bce2c5756d6f38002d5b58b65dd60002e9800280758b62c5601d6f39775d5b5bce
noncomputable def c3189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761685609382) c3189trl c3189trr
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23771952569) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 7 3 5 0x175de2bb80b15dd658ac0028000), c3189t⟩
theorem c3189tll_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tll.values = true := by
  decide +kernel
theorem c3189tlr_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tlr.values = true := by
  decide +kernel
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15389313) c3189tll c3189tlr (by decide +kernel) c3189tll_closed c3189tlr_closed
theorem c3189trl_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189trl.values = true := by
  decide +kernel
theorem c3189trr_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189trr.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761685609382) c3189trl c3189trr (by decide +kernel) c3189trl_closed c3189trr_closed
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23771952569) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 23075661297
noncomputable def c3190tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28003b9d000001dda540005db769500003bb4a06358b6ed75c0000000ca0400036ed2818d623bb5d72358800375c01623bb5d7235880001800000000060005380001800162000dd70058b6ed75c
noncomputable def c3190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadbb6f14b1ab6edbc52c6a3bb6f16b1a8003bc5000a3bb6f16b1a8eedbc58d62dbe6aa63588ef9aa90162dbe6aa63588019aa9ac5400032940588019aa901623be6aa4b1a8003bc5
noncomputable def c3190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761551391909) c3190tll c3190tlr
noncomputable def c3190trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d6200254e80588ef353a000b76de2d8002800038e000a01de2d8058800953a016376ddb5405880776d58d6201ddb54b155db7ccd2c5401df336b150077ccdac5576df336358ddb76d5
noncomputable def c3190trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c5d76de6deb175db79b72c5c01de6dcb17000048fac5c000123eb1700779b72c6b76de398b1a80778e6ac6a01de398b1a80008e60162dbcd4ea358b6f353aac6a000239ab1addb78e6
noncomputable def c3190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428953900346) c3190trl c3190trr
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962108636101) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb80776dda3bb40018000), (unpackWindows 6 3 5 0x2b1a96358d6202c40028000), c3190t⟩
theorem c3190tll_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tll.values = true := by
  decide +kernel
theorem c3190tlr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tlr.values = true := by
  decide +kernel
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761551391909) c3190tll c3190tlr (by decide +kernel) c3190tll_closed c3190tlr_closed
theorem c3190trl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190trl.values = true := by
  decide +kernel
theorem c3190trr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190trr.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428953900346) c3190trl c3190trr (by decide +kernel) c3190trl_closed c3190trr_closed
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962108636101) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 23075981297
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fef00fc03fd3c308303e003c40ff1000c0f0303c33030fd
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 23076621297
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff40ff13ff3000f10c3f4fff03c330f0f0000c0f0303cfc0f3cc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc03f0cff83ffef03fc303e0ccf8f3c20fff4f0c23ff083f3e
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 23077261297
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff4f3fdfc3f430fd3c3f403fd03fc4ffcc003c4f0cc000c0f0303cf33f03d
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fffcffff00fc33fe0fffbc0ff3ffc8f0f23cfc8fffd03ff43ffdffff4303e
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 23077421297
noncomputable def c3194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcaf35bd5d70000000328101635bd5d722bc8ef575ccaf23bd5d722bcd6f575ccaf2000dd70058800375c8af2000dd722bc8000180000000006000538000180caf200006000588ef575c
noncomputable def c3194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d6f5bc52c56000ef972bcdeb7aad01637adeab62bcdeb7aad000a3bd6f140588077aad8af201deab40005eb769500015bb4a040000077695000a000ee772bc8077aad
noncomputable def c3194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15651457) c3194tll c3194tlr
noncomputable def c3194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1623bcd6ea2bc8ef35ba8af200256e8002deb78b6016200256eb2bc80095ba5e560003298002800038e2c560003298b15d6f5be52c563bd6f957958ef5be55e575bd6f9400280778b6
noncomputable def c3194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb175eb79d75e5d7ade75cb1700779d72c5c000123d797000048f5e5c01de75d7958077cce2c577adf33b2bcd6f35ba01635bcd6ea2bcd6f35ba2c5601df339795deb7cce
noncomputable def c3194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486589597114) c3194trl c3194trr
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679080933) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8077adea3bd40018000), (unpackWindows 7 3 5 0x195e62bc80b15e5658ac0028000), c3194t⟩
theorem c3194tll_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tll.values = true := by
  decide +kernel
theorem c3194tlr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tlr.values = true := by
  decide +kernel
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15651457) c3194tll c3194tlr (by decide +kernel) c3194tll_closed c3194tlr_closed
theorem c3194trl_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194trl.values = true := by
  decide +kernel
theorem c3194trr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194trr.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486589597114) c3194trl c3194trr (by decide +kernel) c3194trl_closed c3194trr_closed
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679080933) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 23077901297
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f200ff4f0f203fc4ffcc003c430fd03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc33fe0fff8fff203fc83ff20c0f8c0ff
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 23078061297
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd03ff40ff10c3f403fd3cf30ffcc000c0f0303c33000f1
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff0c0f833fe3c3c8f3f23ffc83ffe
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 23078221297
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fef00fc03fd3c3c8303e003c40ff1000c0f0303c33030fd
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 24483341297
noncomputable def c3198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28003a9d000001d5a5400055b569500003ab4a06378b6ad7540000000ca0400036ad2818de23ab5d52378800375401623ab5d5237880001800000000060005380001800162000dd50058b6ad754
noncomputable def c3198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadab6b14b1bb6adac52c6e3ab6b16f1b8003ac5000a3ab6b16f1b8eadac58de2dae6ea63788eb9ba90162dae6ea63788019ba9bc5400032940588019ba901623ae6ea4b1b8003ac5
noncomputable def c3198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761551391909) c3198tll c3198tlr
noncomputable def c3198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc6e0002398b1b80758e6000b56d62d8002800038e000a01d62d8b1b80008e6016356d5b7405880756dd8de201d5b74b1555b5ccd2c5401d7336f150075ccdbc5556d7336378d5b56dd
noncomputable def c3198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162dacd4ee378b6b353b01623acd4ec058800953b8de200254ee3788eb353b2c5d56d66dcb1700759b7bc5c01d66dcb17000048f2c6f56d639af1bd5b58e6bc5c000123ef1755b59b7
noncomputable def c3198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197863142) c3198trl c3198trr
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237254716101) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 6 3 5 0x2f1b96378de202c40028000), c3198t⟩
theorem c3198tll_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tll.values = true := by
  decide +kernel
theorem c3198tlr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tlr.values = true := by
  decide +kernel
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761551391909) c3198tll c3198tlr (by decide +kernel) c3198tll_closed c3198tlr_closed
theorem c3198trl_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198trl.values = true := by
  decide +kernel
theorem c3198trr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198trr.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197863142) c3198trl c3198trr (by decide +kernel) c3198trl_closed c3198trr_closed
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237254716101) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 24867341297
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff40ff13ff3000f10c3f4fff03c330f0f0000c0f0303cfc0f3cc
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc03f3cf0cffc3f03fc33fe0fff8333e0fff4303e0fcf8f0c3
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 25123341297
noncomputable def c3200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff4f3fdfc3f430fd3c3f403fd03fc4ffcc003c4f0cc000c0f0303cf33f03d
noncomputable def c3200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fffcffff00fcf3f33ffcfc0ff0fff8303e0cff8fffd03ff43ffdffff4f0f3
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3200t⟩
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tl.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tr.values = true := by
  decide +kernel
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 25187341297
noncomputable def c3201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcaf37addd50000000328101637addd522bc8eb7754caf23addd522bcdeb7754caf2000dd5005880037548af2000dd522bc8000180000000006000538000180caf200006000588eb7754
noncomputable def c3201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2deb7ac52c56000eb972bcd6f5bad01635bd6eb62bcd6f5bad000a3adeb140588075bad8af201d6eb400056f569500017ab4a040000075695000a000ea772bc8075bad
noncomputable def c3201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15389313) c3201tll c3201tlr
noncomputable def c3201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e575bd7338b17000048f5e5601d7338002d6f58b62c5601d7338b15d6f5cce5e560003298002800038e2c560003298b15deb7ae52c563adeb957958eb7ae55e577adeb9400280758b6
noncomputable def c3201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1756f59df5e5d5bd677cb1700759df8af37acd6ef2bcdeb35bb5e5c01d677e2bc8eb35bbcaf23acd6ef2bc80095bb016200256ee2bc80095bb01623acd6ec058deb35bb
noncomputable def c3201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621081719951) c3201trl c3201trr
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679080677) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8eb7adea01d40018000), (unpackWindows 7 3 5 0x195e62bc80b15e5658ac0028000), c3201t⟩
theorem c3201tll_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tll.values = true := by
  decide +kernel
theorem c3201tlr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tlr.values = true := by
  decide +kernel
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15389313) c3201tll c3201tlr (by decide +kernel) c3201tll_closed c3201tlr_closed
theorem c3201trl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201trl.values = true := by
  decide +kernel
theorem c3201trr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201trr.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621081719951) c3201trl c3201trr (by decide +kernel) c3201trl_closed c3201trr_closed
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679080677) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 25507341297
noncomputable def c3202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3f00fc03fd0c0f833fe003c40ff1000c0f0303c33030fd
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3202t⟩
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202t.values = true := by
  decide +kernel
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 2595341397
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff10c3f73ff103fc43ff13ffc400f1303c4f0cc000c0f030fc333c0f1
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffcff8330fccc3f303e0cffbc3fd00ff4c3fd0c0f8f3fe
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 5283341397
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f430fd3ffc43ff1cffc7fff1f03c400f1303c4f0cc000c0f030fc3300ff1
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cc0c3f030f330f3cffb303e0cffbc3fd00ff4c3fd0c0fbf3fe
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 5987341397
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd00ff7fff1cffc4fff10c3f400f103fc4f0cc000c0f030fc3303ff1
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ff03cc330fccc3cf3fefcffb303ef0ff4303e0cff8c0f3
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 8995341397
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccfe3ff8c0f3ff4c3e00f4cfd0ff4f3e
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 10275341397
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f1f033f0cf333f30f3c3c3000c0c303cc3ff0
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cf3e33f8ffe3ff403e03f4cfd0ff4c3e
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 15395341397
noncomputable def c3208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c56540004575595000038aca06697aeab6540000000ca040002eab2819a5e38ad9526978003644015e38ad9526938000180000000006000538000180015e000d910057aeab654
noncomputable def c3208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598e2b4b19a6638ad2c405980034b1016755d5696699d5755a59a66000d2c669980715a5016715d5695334800389d000a000e274b34800389d016601c5696699c5755a5
noncomputable def c3208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89609621) c3208tll c3208tlr
noncomputable def c3208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd201c5eb8002c5757ae000a01c5eb8b34800038e4cd20000e38b3480717ae4cd2baaeb34002aeabacd2cd2baaeb34b348e2bacd9a66baad2c40028e2bacd4cd238aeb34002800038e
noncomputable def c3208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb34d56c9bf4cd355b26fd334c56c9bf000b15b26fcb34c56c9bf000b55b26fc002806c9bf2cd201b26fcb34d5757ae4cd315d5eb8002d5757ae4cd355d5eb9334806c9bf
noncomputable def c3208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770079938478) c3208trl c3208trr
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24073909425) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d62ba80715d5638ac0018000), (unpackWindows 6 3 5 0x269980b34cd259a40028000), c3208t⟩
theorem c3208tll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tll.values = true := by
  decide +kernel
theorem c3208tlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlr.values = true := by
  decide +kernel
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89609621) c3208tll c3208tlr (by decide +kernel) c3208tll_closed c3208tlr_closed
theorem c3208trl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trl.values = true := by
  decide +kernel
theorem c3208trr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trr.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770079938478) c3208trl c3208trr (by decide +kernel) c3208trl_closed c3208trr_closed
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24073909425) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 18083341397
noncomputable def c3209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x166ddb5db00598ead76cbe663ab5db00598003754000000006000548000180be660000602f998003754
noncomputable def c3209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b6eda540000075695000156eda54b75000038d0000000ca040000ead2810000ddb4a07375000038d
noncomputable def c3209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271078369132) c3209tlll c3209tllr
noncomputable def c3209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcdd401d62d6f9bb771ca92dd401d62d6f9b8eb1ca9016e001f2a6f9b8007ca9016e3ac72a405bb771ca9
noncomputable def c3209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcdf23ab77740028eadddd2df23ab7774b7c8003acdcdd556ee2d4b756dbb8b5cdd5b6ee2d737c8003acd
noncomputable def c3209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787411089589) c3209tlrl c3209tlrr
noncomputable def c3209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103653) c3209tll c3209tlr
noncomputable def c3209trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6fb6edb96f9bd5bb6e5016fb6edb96f9b80756e52df2ddb777737cb76dddd016e01d5b9405bd5bb6e5
noncomputable def c3209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2df356ee718b7c80759c6cdf201d6718002d5bb9b62df2000267b37c800099e000a01d66d8002edbb9b6
noncomputable def c3209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3209trll c3209trlr
noncomputable def c3209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6eddb54eef9b8ead53b016eddb54eef9b800353b2df3b6ee71b37cedbb9c6016e000d4ec05b8ead53b
noncomputable def c3209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcdf3b6baf3c002edaebcf2df3b6baf3cb7cd5aebcf2df201baf3f37c806ebcf000b56baf3f37cd5aebcf
noncomputable def c3209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671542223) c3209trrl c3209trrr
noncomputable def c3209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538203425222) c3209trl c3209trr
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729210333) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b6eeadd80756eda3ab40018000), (unpackWindows 6 3 5 0x337c96f9be6e02dc0028000), c3209t⟩
theorem c3209tlll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlll.values = true := by
  decide +kernel
theorem c3209tllr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tllr.values = true := by
  decide +kernel
theorem c3209tll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271078369132) c3209tlll c3209tllr (by decide +kernel) c3209tlll_closed c3209tllr_closed
theorem c3209tlrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrl.values = true := by
  decide +kernel
theorem c3209tlrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrr.values = true := by
  decide +kernel
theorem c3209tlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787411089589) c3209tlrl c3209tlrr (by decide +kernel) c3209tlrl_closed c3209tlrr_closed
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103653) c3209tll c3209tlr (by decide +kernel) c3209tll_closed c3209tlr_closed
theorem c3209trll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trll.values = true := by
  decide +kernel
theorem c3209trlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trlr.values = true := by
  decide +kernel
theorem c3209trl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3209trll c3209trlr (by decide +kernel) c3209trll_closed c3209trlr_closed
theorem c3209trrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrl.values = true := by
  decide +kernel
theorem c3209trrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrr.values = true := by
  decide +kernel
theorem c3209trr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671542223) c3209trrl c3209trrr (by decide +kernel) c3209trrl_closed c3209trrr_closed
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538203425222) c3209trl c3209trr (by decide +kernel) c3209trl_closed c3209trr_closed
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729210333) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 18723341397
noncomputable def c3210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff4f0fdfc0f430fdfc3f4ffcc003c4f0cc000c0f0303cf300ff1
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfcf3f30fff8f0f33ffcffffd0c0f83ffdfcff40ffd3fff433fe
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3210t⟩
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tl.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 18787341397
noncomputable def c3211tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c565400046b7595000038aca06697d6f565c0000000ca0400056eb2819a5e38d59726978003644015e38d59726938000180000000006000538000180015e000d910057d6f565c
noncomputable def c3211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13348e35bcd000b5bd6f340028e35bcd01677adea96699deb7aa52cd238d6f366998071aa501671adea95334800389d000a000e274b34800389d016601c6a96699c6b7aa5
noncomputable def c3211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99317141) c3211tll c3211tlr
noncomputable def c3211trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd37addf5805980034b34cd31addf5933480717d62cd31addf58b34deb77d6000b7addeb800280717ae000b1addeb8b34800038e4cd35bd6f34002800038e4cd20000e38b3480717d6
noncomputable def c3211trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb34deac9bf4cd37ab26fd334c6ac9bf000b1ab26fcb34c6ac9bf000b7ab26fc002806c9bf2cd201b26fc059d6f54b3016638d52ce6998e354b39a675bd52cd334806c9bf
noncomputable def c3211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652544971955) c3211trl c3211trr
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770098289613) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ade35bd6f51c6a01c40018000), (unpackWindows 6 3 5 0x269980b34cd259a40028000), c3211t⟩
theorem c3211tll_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tll.values = true := by
  decide +kernel
theorem c3211tlr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlr.values = true := by
  decide +kernel
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99317141) c3211tll c3211tlr (by decide +kernel) c3211tll_closed c3211tlr_closed
theorem c3211trl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trl.values = true := by
  decide +kernel
theorem c3211trr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trr.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652544971955) c3211trl c3211trr (by decide +kernel) c3211trl_closed c3211trr_closed
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770098289613) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 20643341397
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcffe0c0cc3f30f8f3e33f43fd3ff4cfe
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 21283341397
noncomputable def c3213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33ff0f0300f000c3c30fcc3cf0
noncomputable def c3213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f13fc40f13333cccff30cf1
noncomputable def c3213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3213tll c3213tlr
noncomputable def c3213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3e0ff4ffdfff7c3e
noncomputable def c3213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0ccfc3f
noncomputable def c3213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3213trl c3213trr
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3213t⟩
theorem c3213tll_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tll.values = true := by
  decide +kernel
theorem c3213tlr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tlr.values = true := by
  decide +kernel
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3213tll c3213tlr (by decide +kernel) c3213tll_closed c3213tlr_closed
theorem c3213trl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213trl.values = true := by
  decide +kernel
theorem c3213trr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213trr.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3213trl c3213trr (by decide +kernel) c3213trl_closed c3213trr_closed
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 23076301397
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf333cf0ffc033000c3c30fcc0c0c
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33f8ffe00fcc3e3cf8ffd33f43fd03080fe
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 23077901397
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf3303f0ffc3f3000c3c30f3c0c0c
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33f8ffe00fcc3e3cf8ffd33f43fd03c80fe
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 35341457
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f40ff1fc0f430fd3cff0fffc000c0f0303c3f000f1
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffbfffd0c0f833fe03ff43ffd0cff4f3fdfcff4fffd
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 35341477
noncomputable def c3217tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ed7a6296c4015e38a5b11ed78e296c4015e98a5b1005780036c40000000060005380001807b4e0000601ed780036c4
noncomputable def c3217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15e01c52d4af6800389d6bda000e2740004531595000038aca04000262b281000001c5654002800389d
noncomputable def c3217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3217tll c3217tlr
noncomputable def c3217trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6bda98a62f4002a6298bd2bda98a62f4af68e298bd015f14c52d5ed7c5314b5000a38a62f5af68e298bd
noncomputable def c3217trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb14c5eb9af6c5317a6000a01c5eb9af680717a62bda0000e39af6800038e2bda01c5e98af6c5317a6
noncomputable def c3217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c3217trl c3217trr
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119432606901) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x229880714c5238a40018000), (unpackWindows 6 3 5 0x1ed780af6bda57b40028000), c3217t⟩
theorem c3217tll_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tll.values = true := by
  decide +kernel
theorem c3217tlr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tlr.values = true := by
  decide +kernel
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3217tll c3217tlr (by decide +kernel) c3217tll_closed c3217tlr_closed
theorem c3217trl_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217trl.values = true := by
  decide +kernel
theorem c3217trr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217trr.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c3217trl c3217trr (by decide +kernel) c3217trl_closed c3217trr_closed
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119432606901) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 2595501497
noncomputable def c3218tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e000e7d27fb807d9c49fef17f6710bb58000180000000006018530000180015600006027fb8000180
noncomputable def c3218tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbcd83ec62540003fb1281bcf000012340000003281016fd8be7d27fbf62f9f4bcd80000a040000fb1281
noncomputable def c3218tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747571124724) c3218tlll c3218tllr
noncomputable def c3218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd8bfb767fbbfb17cdbcfe000fb767fb8fb17cdbcf117f6b1405b8fb17cd016efec5f36f3c3fb1abdfde7d8c7ec6f3c0fb1abd6176000fab400045fd8959b0a000f6640028003ead2de7d8c7ec6f3c007dac5
noncomputable def c3218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 514197) c3218tll c3218tlr
noncomputable def c3218trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6176000163a6c28000302000a0001638b79c5fd8fd2de601f63f7f79807d8fdfde717f63f7f79bfb5fe1fde63ed7f84b79bfb5fe1fde7d8d7f84b798009fe1fde60027f84b79f635fe12de63ed7f866c2807d8ed
noncomputable def c3218trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfde7d8bf1dff79bfb1c3ffde6000f1dff798fb1c3ffde6000183cb798fb1c3f2de6fec70fef3fc5fdbd6bcfefec6f5af3f807dbd6000b17f6f1af3f8fb1bc6bcfefec6f18002807dbc6bcfe3ec6f58b79800060f
noncomputable def c3218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246861061030) c3218trl c3218trr
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246984986333) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117f403ebfb11f63d8bc0018000), (unpackWindows 10 3 5 0x2f3fb0bb9fee02dff7996f3bcd936140028000), c3218t⟩
theorem c3218tlll_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlll.values = true := by
  decide +kernel
theorem c3218tllr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tllr.values = true := by
  decide +kernel
theorem c3218tll_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747571124724) c3218tlll c3218tllr (by decide +kernel) c3218tlll_closed c3218tllr_closed
theorem c3218tlr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlr.values = true := by
  decide +kernel
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 514197) c3218tll c3218tlr (by decide +kernel) c3218tll_closed c3218tlr_closed
theorem c3218trl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trl.values = true := by
  decide +kernel
theorem c3218trr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trr.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246861061030) c3218trl c3218trr (by decide +kernel) c3218trl_closed c3218trr_closed
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246984986333) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 2595661497
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff13ffc400f103fc43ff1fc3f0c031000c0f0303c3f3c031
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fefc03c303e0cff8f3fe30ff7c3fd0c3f730fd00ff73002
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 2595821497
noncomputable def c3220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1c03c7c031003c4f0fc000c0f030fc3f00ff1
noncomputable def c3220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f3cffbf3fe0cffb30020c0fb33fec000bc3fd0000b03fdcc3f403fd30ff4c002
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3220t⟩
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tl.values = true := by
  decide +kernel
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tr.values = true := by
  decide +kernel
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 2596461497
noncomputable def c3221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf6f2810000ddbca063da80198ecac540000a040000003281016a000e3b005aeded8ec0000000060005480001808f6a00032623daeded8ec
noncomputable def c3221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ae76f6c58f6b9dbdb16b1b033b9bd016addbdb163dab76f6c52d62033faa7b5880cfea9000001ede540003dbb795000a000f696b1b3dbb9bd
noncomputable def c3221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960574670741) c3221tll c3221tlr
noncomputable def c3221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b58833b7f58a8a0000c08b58bdbb7f5ed62f6edfd4b58833b7f5ed62ddcfb64b58e773ed9ac7bb7b7756b1e8019dd52d62ddcfb67b58e773ed9
noncomputable def c3221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b58e76fb37ed62000159cb58b76fb37ed62ddbecdcb58e76fb37ac7af6eeb3ab1e833baceac7a001aaf8002807babe000af6eeaf8b58800050f
noncomputable def c3221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3221trl c3221trr
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786357717) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x19dbdbb00f600673b7b76fdbda00180018000), (unpackWindows 8 3 5 0xac7b1ed405af6b12d6358a80028000), c3221t⟩
theorem c3221tll_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tll.values = true := by
  decide +kernel
theorem c3221tlr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tlr.values = true := by
  decide +kernel
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960574670741) c3221tll c3221tlr (by decide +kernel) c3221tll_closed c3221tlr_closed
theorem c3221trl_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221trl.values = true := by
  decide +kernel
theorem c3221trr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221trr.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3221trl c3221trr (by decide +kernel) c3221trl_closed c3221trr_closed
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786357717) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 2596781497
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1c3fc700f103fc7cff1f00c40031c00c4f0fc000c0f030fc3f000f1
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003ff00f0003f33fefcffb000f0c0f83002cc00b03fdcc3f403fdf0ff433fe
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 2597101497
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1003c40ff13ffc7f0fc000c0f0303c3f3c031
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33fefcffb3032cc3f403fdf0ff4303e
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 2) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 2) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 2) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 2597261497
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7f031003c40ff1fc3f3c031000c0f0303c3f0f031
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c303e0cffbf3fef0ff730320c3f730fd00ff7f032
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 2597421497
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40ff13ffc7fff1fc3f3c031000c0f0303c3f000f1
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0c0f833fefcff8f03200ff7c3fdcc0cbf032
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 2) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 2) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 2) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 2597901497
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc40ff1f00c400f10ffc4f0fcfc3f0c0fc000c0f030f03f0c031
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03ff00f0cff8f3fefcffbc3fdcc0c803fd0c3f730fd30ff4303e
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 2598381497
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1c00f7c0f103fc4fff1fc3f3c031000c0f0303c3f000f1
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c33fefcffbf00fcc0c8303ecc3f403fdf0ff7303e
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 3875501497
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc7c0f103fc4fff13c3f3f0fc000c300303c0c000f1
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc0f833fefcffbc002cc3f403fdf0ff4303e
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 3875661497
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c70031300c4f0fc000c0f030fc3f300f1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f3cffbf3fe0cffb30020c0fb33fef0008c3fdf0ff403fd0c3f730fdc0ff43002
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 2) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 2) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 2) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 3875821497
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc430fdc3fc7cff13ffc400f1c03c4f0fc000c0f030fc3f00ff1
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fefc03c303e0cffb33fe0000b000200ff703fdf0ff7c002
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 2) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 2) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 2) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 3877261497
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc400f103fc4fff1fc3f33031000c0f0303c3f3f031
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c303e0cffbf3fef00c8f032cc3f403fdf0ff7f032
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 3877421497
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fff1fffc430fdfc3f000f1000c0f0303c3f00ff1
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0c0f833fefcff8f032f0ff7c032cc0cbf032
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 3878221497
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03cf3fefcff8303e3c3cbf0f20cff803fd03fc430fdfc3f000303c0c0f0fc003c7c032
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 2) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 8995341497
noncomputable def c3234t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fefc03c30fd00ff4303e003c40ff1000c0f0303c3f0f03d
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3234t⟩
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234t.values = true := by
  decide +kernel
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 10275341497
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f403fd03fc4fffc003c430fd3c3f3f3f0fffc3f030000c0f030fc3c0f3fc
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf3fffcffc03c33fe0fffbf0cf3ccf8303e3c0f83ffd3cff40ffd3fff4ff3e
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 2) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 2) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 2) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 14115341497
noncomputable def c3236tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be63badf70058aeeb7d48be6000df726f980037dc9bd2000060005880037d40000000060005380001808bd200006000588eeb7d4
noncomputable def c3236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cde000ee940005d75695000a000ea74b178003ba500003ab4a040002ead2818be6bbadf726f9aeeb7dc0000000ca040000075695
noncomputable def c3236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678330406876) c3236tll c3236tlr
noncomputable def c3236trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c5ebbaef34002aeebac52c5e3baef35f378eebbcd8be775dd6f66f9dd775bd8be601dd6f66f980775bd016375dd6f40028eebac5
noncomputable def c3236trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f37dd779af2c5e01de6bdf3780779af2c5f75de6bcb17800048f000a0000e3800280758b6000b75d62d9f37800048f
noncomputable def c3236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145251146701) c3236trl c3236trr
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757026749) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01deeba80755dd63bac0018000), (unpackWindows 7 3 5 0x137ce2f980b17cde58bc0028000), c3236t⟩
theorem c3236tll_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236tll.values = true := by
  decide +kernel
theorem c3236tlr_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236tlr.values = true := by
  decide +kernel
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678330406876) c3236tll c3236tlr (by decide +kernel) c3236tll_closed c3236tlr_closed
theorem c3236trl_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236trl.values = true := by
  decide +kernel
theorem c3236trr_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236trr.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145251146701) c3236trl c3236trr (by decide +kernel) c3236trl_closed c3236trr_closed
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 2) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757026749) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 15395501497
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f40ff13c3c7f0f1fc0f7f0313cff0fffcfc0c00030f00c0f0303c3f000f1
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffc3ffefc0f833fefc0fff0023fff7fffd03ff433fd3cff7f3fd0fff4303e
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 15395661497
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff1003c40ff10ffc4c031f00c4f0fc000c0f030fc3f3f031
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf03f0c0f833fe3cffbc3fdcc00803fd0c3f730fd30ff7f002
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 15395821497
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff10c3f7cff103fc70ff13ffc7f031003c4f0fc000c0f030fc3f300f1
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf03f0c0f833feccffb0002f000bc3fd00ff703fd0000bf002
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 15396461497
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f403fd0c3f4f03dfc0f4f0fd003c4fffcfc0c4f0fc000c0f0303cff00ff1
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffffffffc0fc33fe0fffbf0fffc008fffdffff40ffd3cff7f3fd0fff4303e
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
