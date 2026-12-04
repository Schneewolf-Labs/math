import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1718M : Machine 4 := unpackMachine4 20556645357
noncomputable def c1718tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe5d005bebc0054016faf02dd005bebc2f74016faf0017000020711cc000081c000000006000003d6f180000005bd8525cc000081c
noncomputable def c1718tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x397badf5ba1016eb7d6e84b7badf5ba1bdeeb7d6e840002dec281972405bebc000000032810000b78ca04002adf5ba1
noncomputable def c1718tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222188137200) c1718tlll c1718tllr
noncomputable def c1718tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47240000e0ae8e0010de1e4b800437840540000382e4b8b7d6f240028010de1972eb7d6e84a8e2df5bc9ba38b7d6f24a8e0010de1
noncomputable def c1718tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x392e016f92ee4b800024b8a8e016f92eba3805be4b8a8e000092e000a0001038002816f40e000af5bd03ae8e000092e
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596576166786) c1718tlrl c1718tlrr
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222905912225) c1718tll c1718tlr
noncomputable def c1718trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9724002f8faf74000be3ee5d0002f8f91c9000be3e000af5bd6c8054000be3eba38f5be4bb92e3d6f92e000a05bd6c8b74000be3e
noncomputable def c1718trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b816f456017600017091cd80005c2973600017091c92debe3e2dd0b7af8faf742debe3ee5d0b7af8fa5c92debe3e
noncomputable def c1718trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22596730430) c1718trll c1718trlr
noncomputable def c1718trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11cbbd6f4562deef5bd15af7bbd6f456e5eef5bd15a5cb816f456bdee05bd15b97b816f456472e05bd15805bbd6f456
noncomputable def c1718trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x392e000b7ef000a002dfbca8e000b7efba38002dfbee8e0007c4b0000b7ade5c0028007c232a38001f12f92e0007c4b
noncomputable def c1718trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597311673430) c1718trrl c1718trrr
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789067527254) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725377022254) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3d6f02deb7ac0058000), (unpackWindows 17 3 5 0x725cba3854725cba397e5ef7bdcb7b80b797248e4b9745ee82dd002a00028000), c1718t⟩
theorem c1718tlll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlll.values = true := by
  decide +kernel
theorem c1718tllr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tllr.values = true := by
  decide +kernel
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222188137200) c1718tlll c1718tllr (by decide +kernel) c1718tlll_closed c1718tllr_closed
theorem c1718tlrl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlrl.values = true := by
  decide +kernel
theorem c1718tlrr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlrr.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596576166786) c1718tlrl c1718tlrr (by decide +kernel) c1718tlrl_closed c1718tlrr_closed
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222905912225) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trll.values = true := by
  decide +kernel
theorem c1718trlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trlr.values = true := by
  decide +kernel
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22596730430) c1718trll c1718trlr (by decide +kernel) c1718trll_closed c1718trlr_closed
theorem c1718trrl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trrl.values = true := by
  decide +kernel
theorem c1718trrr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trrr.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597311673430) c1718trrl c1718trrr (by decide +kernel) c1718trrl_closed c1718trrr_closed
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789067527254) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725377022254) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 7756645377
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0e3ccb0f23c38c3203c7032cc300300cc300cc333332
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9036645377
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fc8c0e330f03230c833100c300c03c4cf2
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 20556645377
noncomputable def c1721tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a240739d5116939ce72c2a240039d5005901ce75445a40001cb1169000e72c000000006000003aad18001640001c7116901ce72c
noncomputable def c1721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a000396e805401d5b360150e756cd916800005ba01500000e08002800040e2a24e739d5000000032810001568ca04002baad40e
noncomputable def c1721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23951370068) c1721tll c1721tlr
noncomputable def c1721trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2c073a15805439ceaca2a2ce73ab28a8b000e8560150073ab28a8b01ceaca45a0e7396e8002800eaca2a2c003ab28002b9ceaca
noncomputable def c1721trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5439d595b2a2c072e50ca8b39cb9430150075656c002b9d592300000755a5c00039d5697000a001e48ca8b000b943
noncomputable def c1721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724567910486) c1721trl c1721trr
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150285754) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe7540eab9ce039c0039d568000), (unpackWindows 4 3 5 0x2a2c02a00028000), c1721t⟩
theorem c1721tll_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tll.values = true := by
  decide +kernel
theorem c1721tlr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tlr.values = true := by
  decide +kernel
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23951370068) c1721tll c1721tlr (by decide +kernel) c1721tll_closed c1721tlr_closed
theorem c1721trl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trl.values = true := by
  decide +kernel
theorem c1721trr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trr.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724567910486) c1721trl c1721trr (by decide +kernel) c1721trl_closed c1721trr_closed
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150285754) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21836645377
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c00ff0c338c00e0c038c0c3300c803f1c00c8c00c000c3000c003c43032
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 76717437
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc43f1cfc7ff103c403cc0f00f000c0c30c3c30f1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c33c0ff03c30fcce0c0cc0ec0cb00e333b303
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 7756645457
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fcf0c3103c733c00c303c0cf0f3c
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333cc0ef3c7032f0cbc0e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 23116645457
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4032c0c8c3100c003cc0f00f1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff0c3330f3ce30380ce0f380c3
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 21836645477
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3f13fc7ff103c70f100c003cc0f03f1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccc3f30c0fff3380c3c038c0e333b0c3
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 76709537
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6554004f362b550013cd8000a004f3614c50013cd82d54004f3600044f2e99c0001974f2818ab000099c0000000060005b000099caaac0002670aab02799c4
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e679aa901540000e08b5a8279aa9656a09e6aa6b5a8279aa9aa9809e6aa405a8279aa90000000ca040003a79281000009e5c554ca8279aa9
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22900063448) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa60013566532a004d59ab55000064e01553cb9938b55027964e2a9809e62e94c5000064eaa980000e080004f2e382000a0001439955000064e
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b550007b3301553cc6ccd4c50007b332d54001eccd9550007b33016b3ccd59800065c7403656a004d59ab5a8013566000b974d5980028007b2b
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780207732070) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827728258) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13ccf33cba6004e7970000), (unpackWindows 13 3 5 0x56b5656a5ad54ca80b5aa995aa995516aa531402a80028000), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22900063448) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780207732070) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827728258) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 76717537
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4c03c003c4003c30fc3c3f0c00f003f00c3c330f0303c00030003c300f0f03c303f0
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34fff1fffc43ff133fc7cff1cffc40ff13cfc7f3f10cfc703f130fc7c3f1ccfc70ff1
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf38f0cefc33830ce3033bc0cecc33bc00ec0038c00ec00c8c3cdf0f340032300c8300e
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30fc0c30c30f00c3ffc0c00c33030f3f03f3c0c3f03c3c0cf3cefcf380f0333c0cff03
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 76789537
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21550013cd8000197cf2800028013cd86414004f362aab000099c0000000060005b000099c82ac00026700044f2f99c
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0a15a8279aa9ad6a09e6aa54c80279aa90000000ca040003e79281000009e5e5590a8279aa9
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977754594520) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c800135668554000193ab55000064e01553cbd938aa6027983eaa980000e080004f2f382000a0001439905000064e
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad54001eccd9050007b338554001eccc00065e7403856a004d59ab5a8013566000b97cd5980028007b2b
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720805569894) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243583542146) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x279cbe6004e7978000), (unpackWindows 11 3 5 0x15ad615ab21553205532b5542aa641402a80028000), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977754594520) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720805569894) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243583542146) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 76797537
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5314004f36000402798bc000a004f362aab000099c0000000060005b000099c62ac00026700004f31ca0
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6a09e6aa54ca8279aa9656a09e6aa40000279795ad54004f3600000003281000198e4a04aa60279aa9
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1740804013272) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3cc5599955000064ead540001938055027964662980000e0aaa60000382000a00014394c5000064e
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad54001eccd4c50007b336554001eccc0004f2f403532a004d59995a8013566ad6a004d5980028007b2b
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731755132262) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4f2004e7988000), (unpackWindows 10 3 5 0x2b5ab2b5532a5532b5532aa531402a80028000), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1740804013272) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731755132262) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 7756645577
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332cff00f1c0cb33c00c0330c0f30fc
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cc0e33cb3f23fc8f0e
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 9036645577
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff23038cc303c703200c303c0cc4cf2
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 20556645577
noncomputable def c1733tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a4003df514a9000f7d482a4003df52d09000f7d452a40001e720a9000079c000000006000003ead18001640001e72d09000079c
noncomputable def c1733tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb424f7bdf50a893def7d452a4f7bdf520a93def7d4b42407bdf5116901ef7d42a2407bdf514a901ef7d482a407bdf500593def7d4
noncomputable def c1733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23892785108) c1733tlll c1733tllr
noncomputable def c1733tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d6cd8002800040e000afab503805401f5b3652940000e0a0a500003820000000ca0400055a328101500000e0ad050000382
noncomputable def c1733tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41407bd4f9168000f53e529407bd4fa0a501ef53e5294003d4fa0a5000f53e829400014fad05000053e45a000014fad05000f53e
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418681386302) c1733tlrl c1733tlrr
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196481771476) c1733tll c1733tlr
noncomputable def c1733trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x529407beb2a0a5000facab414003eb29168000faca45a0f7bd4f8002800faca5294f7bd4fa0a53def53eb414f7bd4f94a5000faca
noncomputable def c1733trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2cf7beb2a0a53defacab414f7beb291683defaca000af7beb280543defacab41407beb2916801efaca2a2c07beb294a53defaca
noncomputable def c1733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243317136074) c1733trll c1733trlr
noncomputable def c1733trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a0001e4ad4a5000792b8294001e4aed05000792b0000f7d5a5c00280079232a2c07be158a8b3def856000007d5a5c002bdf5923
noncomputable def c1733trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d656d1683df592b2a2c07d650ca8b3df59435294f7d64ae0a53df592b829407d64aed0501f592b45a007d64aed053df592b
noncomputable def c1733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418683439403) c1733trrl c1733trrr
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507359318) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150420798) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7d40fabdef03de003df568000), (unpackWindows 8 3 5 0x2a2c8b42d05414a529402a00028000), c1733t⟩
theorem c1733tlll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlll.values = true := by
  decide +kernel
theorem c1733tllr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tllr.values = true := by
  decide +kernel
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23892785108) c1733tlll c1733tllr (by decide +kernel) c1733tlll_closed c1733tllr_closed
theorem c1733tlrl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlrl.values = true := by
  decide +kernel
theorem c1733tlrr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlrr.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418681386302) c1733tlrl c1733tlrr (by decide +kernel) c1733tlrl_closed c1733tlrr_closed
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196481771476) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trll.values = true := by
  decide +kernel
theorem c1733trlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trlr.values = true := by
  decide +kernel
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243317136074) c1733trll c1733trlr (by decide +kernel) c1733trll_closed c1733trlr_closed
theorem c1733trrl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trrl.values = true := by
  decide +kernel
theorem c1733trrr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trrr.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418683439403) c1733trrl c1733trrr (by decide +kernel) c1733trrl_closed c1733trrr_closed
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507359318) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150420798) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 21836645577
noncomputable def c1734tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16407bdf520a9000f7d4b424003df50b69000f7d482a40001e72d09000079c00000000600059000079c52a40001e714a9000f7d4
noncomputable def c1734tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328182a4f7bdf52d093def7d42da4f7bdf500593def7d482a407bdf52d0901ef7d42da407bdf514a93def7d4
noncomputable def c1734tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419757156308) c1734tlll c1734tllr
noncomputable def c1734tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a5000053e000a07d6cd8002bdf5b36529400014fad05000038201500000e094a5000038282940000e08002800040e
noncomputable def c1734tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb6801ef53e529407bd4fa0a501ef53eb41407bd4fad05000f53e2da000014f94a5000f53e8294003d4f8b68000f53e
noncomputable def c1734tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093718631742) c1734tlrl c1734tlrr
noncomputable def c1734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65720961) c1734tll c1734tlr
noncomputable def c1734trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x829407beb2ad05000faca2da0003eb294a501efaca000a003eb294a5000faca8294f7bd4fad053def53e2da0f7bd4fa0a5000faca
noncomputable def c1734trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b000f856b414f7beb28b683defaca016cf7beb294a53defaca2da007beb2805b01efaca000af7beb2a0a53defaca
noncomputable def c1734trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093720660682) c1734trll c1734trlr
noncomputable def c1734trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a501f592b8294001e4aed05000792b2da0001e4ac0028007923016cf7be15800001f56970000f7d5a5d4a5000792b
noncomputable def c1734trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bdf595b2da0f7d64ac05b01f5943016cf7d650e0a53df592bb41407d64acb6801f592b5294f7d64aed053df592b
noncomputable def c1734trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243317160235) c1734trrl c1734trrr
noncomputable def c1734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24429656150) c1734trl c1734trr
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418746328382) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1efa81f57bde07bc0078000), (unpackWindows 7 3 5 0x2d8b685a0a8294a5280028000), c1734t⟩
theorem c1734tlll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlll.values = true := by
  decide +kernel
theorem c1734tllr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tllr.values = true := by
  decide +kernel
theorem c1734tll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419757156308) c1734tlll c1734tllr (by decide +kernel) c1734tlll_closed c1734tllr_closed
theorem c1734tlrl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlrl.values = true := by
  decide +kernel
theorem c1734tlrr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlrr.values = true := by
  decide +kernel
theorem c1734tlr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093718631742) c1734tlrl c1734tlrr (by decide +kernel) c1734tlrl_closed c1734tlrr_closed
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65720961) c1734tll c1734tlr (by decide +kernel) c1734tll_closed c1734tlr_closed
theorem c1734trll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trll.values = true := by
  decide +kernel
theorem c1734trlr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trlr.values = true := by
  decide +kernel
theorem c1734trl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093720660682) c1734trll c1734trlr (by decide +kernel) c1734trll_closed c1734trlr_closed
theorem c1734trrl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trrl.values = true := by
  decide +kernel
theorem c1734trrr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trrr.values = true := by
  decide +kernel
theorem c1734trr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243317160235) c1734trrl c1734trrr (by decide +kernel) c1734trrl_closed c1734trrr_closed
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24429656150) c1734trl c1734trr (by decide +kernel) c1734trl_closed c1734trr_closed
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418746328382) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 7820661217
noncomputable def c1735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700df3c70f133c43f10cc7f3000c733000c03303cc00f1
noncomputable def c1735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2ccc8c320cc8f3200c83cdcf34ccd03370cdf337032
noncomputable def c1735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1735tll c1735tlr
noncomputable def c1735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338ccefc3b30e3c380cef03b00e3038ff20fcb3f2003830e
noncomputable def c1735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cfc3ff0f0cf0f0ccc3f30c0c3cf38fcec30f3c3
noncomputable def c1735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1735trl c1735trr
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735tll_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tll.values = true := by
  decide +kernel
theorem c1735tlr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tlr.values = true := by
  decide +kernel
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1735tll c1735tlr (by decide +kernel) c1735tll_closed c1735tlr_closed
theorem c1735trl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trl.values = true := by
  decide +kernel
theorem c1735trr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trr.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1735trl c1735trr (by decide +kernel) c1735trl_closed c1735trr_closed
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 20620661217
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13fc3ff000c03f0cfc0031
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cdffc400dc0370cd
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00ec0c8c320038c0e
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fc0c3cf38fceff3b0c3
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 7820677217
noncomputable def c1737tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c1737tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0343f10034cf10cc40f1c3c7cf1
noncomputable def c1737tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1737tlll c1737tllr
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb33230c83323cc80320f373cd333730d03370cdf337032
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1737tll c1737tlr
noncomputable def c1737trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00ecfc8ff20038c0e
noncomputable def c1737trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ce3f38ccefc380cec3383ce
noncomputable def c1737trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1737trll c1737trlr
noncomputable def c1737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fc03c30f033ffc3cf0cfc3f30c0c3c30ccc30f0c00f
noncomputable def c1737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1737trl c1737trr
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tlll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlll.values = true := by
  decide +kernel
theorem c1737tllr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tllr.values = true := by
  decide +kernel
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1737tlll c1737tllr (by decide +kernel) c1737tlll_closed c1737tllr_closed
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737trll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trll.values = true := by
  decide +kernel
theorem c1737trlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trlr.values = true := by
  decide +kernel
theorem c1737trl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1737trll c1737trlr (by decide +kernel) c1737trll_closed c1737trlr_closed
theorem c1737trr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trr.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1737trl c1737trr (by decide +kernel) c1737trl_closed c1737trr_closed
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 20620677217
noncomputable def c1738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13fc3ff000c03f0cfc0031
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f37fcd00c83cdffc400dc0373cd
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1738tll c1738tlr
noncomputable def c1738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bcce0f3b3ce033b0ce003b00e3038cce
noncomputable def c1738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccc3000c0c3c30fcc3
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tll.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlr.values = true := by
  decide +kernel
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trl.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trr.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 140693217
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cf0e330f0f2c0cb33230380cdc03730d3cc003030c033003c70cd
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 7820709217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0e3ccb0f23c38c32c337032c0340300cc00f1cc37332
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 20620709217
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a240039d55169000e73545a40739cd516939ce7350001558ca04059000071d000000006000003aab1800000000ca051690000735
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a00039ae805401d5b2e0150e756cb916800006ba01500000e08002800040e2a240739d5405939ce7552a24e739d54002baab40e
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23892649813) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2c073a15805439ceaca2a2ce73ab28a8b000e8560150073ab28a8b01ceaca45a0e739ae8002800eaca2a2c003ab28002b9ceaca
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5439d595b2a2c073650ca8b39cd9430150075656c002b9d59230000075565c00039d5597000a001e48ca8b000d943
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724567910486) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150286010) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe7540eab9ce039c0039d558000), (unpackWindows 4 3 5 0x2a2c02a00028000), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23892649813) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724567910486) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150286010) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 7820717217
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2300cb303203334c00d30334cccd033c400f1303c73330000c03330300c4ccf1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0cc0cfcc30f33030c30c33c300c0c3003cc00c330e0c03b300eccc383303
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 20620717217
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57b000024740001dfb61501700002476eaf00efdf00000000060000280efdf08abc03bf7c00000003281
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57a80000e08bc88000382f7220000e095751dfbbf9017800023255ee00008c9445477eefe40550000382
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1105180849) c1743tll c1743tlr
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbabc004b98c0028012e638abc004b98e2af0007c530178001df1d5ee00077c7babc001f14c0003f6c4038aae03bd5baeab80ef56e55d4001fcfa2af0000a1ebabc00028791150007f3e022203bd5b80028007c2b
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf603bc0038000), (unpackWindows 12 3 5 0xbabd15795ee00bcbaaf155c088aaea445400200028000), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1105180849) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 7820749217
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf40fdc0f7cf100f433dc3c7f3003c733000c03303cc0cf1
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c8f320ccb33203c8032c0c83fd33f7cfdcff4c32
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383ce0338f0efc3b0ce0c38c0ef03800ecfc8ff2c03b30e
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf3f0ffc3c33fcc30f0f0c33f380c3330f3c3
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 20620749217
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ff000c03f0cfc3ff0
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdffc403dc0f73fd
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0e30c800ec0380ce
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcc303ff0c33f3bfce030ccc3
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 140773217
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c6207d62850c881f58a1646207d6286289000079d01640001e75889000079d2a1807d628400055632818c50003eb2000000032814310003eb2000000001800000faac600002800fac86450003eb2000001f5595
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c50001e4cd0c400079336450001e4ce318800f4564322003d159918800f456000a001e48e314000063e431000018f9914000063e000afaad03988600003828a180000e08002800040e015007d58b8a86000f456
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ea003df558000), (unpackWindows 10 3 5 0x2318b231432254323143228431002a00028000), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 7820789217
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3f73fdc0cb03d00c033003c733d
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cc0e33cb3f23fc8f0e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20620789217
noncomputable def c1748tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8324003df560c9000079db4240001e758c9000f7d50001558ca04059000079d000000006000003eab1800000000ca058c9000079d
noncomputable def c1748tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6324f7bdf5516901ef7d50164f7bdf54a893def7d5632407bdf560c901ef7d545a4003df5405901ef7d52a2407bdf56d0901ef7d5
noncomputable def c1748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094792435669) c1748tlll c1748tllr
noncomputable def c1748tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d6cb8002800040e000afaad03805401f5b2e63180000e0a0c60000382b424f7bdf551693def7d501500000e0ad060000382
noncomputable def c1748tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41807bd8f9168000f63e631807bd8fa0c601ef63e6318003d8fa0c6000f63e831800018fad06000063e45a000018fad06000f63e
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417663550) c1748tlrl c1748tlrr
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253043726293) c1748tll c1748tlr
noncomputable def c1748trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x631807beb2a0c6000facab418003eb29168000faca45a0f7bd8f8002800faca6318f7bd8fa0c63def63eb418f7bd8f98c6000faca
noncomputable def c1748trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2cf7beb2a0c63defacab418f7beb291683defaca000af7beb280543defacab41807beb2916801efaca2a2c07beb298c63defaca
noncomputable def c1748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252175506122) c1748trll c1748trlr
noncomputable def c1748trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a0001e4cd8c600079338318001e4ced0600079330000f7d565c00280079232a2c07be158a8b3def856000007d565c002bdf5923
noncomputable def c1748trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d656d1683df59332a2c07d650ca8b3df59436318f7d64ce0c63df5933831807d64ced0601f593345a007d64ced063df5933
noncomputable def c1748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702419716403) c1748trrl c1748trrr
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507359318) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150421054) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7d40fabdef03de003df558000), (unpackWindows 8 3 5 0x2a2c8b42d06418c631802a00028000), c1748t⟩
theorem c1748tlll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlll.values = true := by
  decide +kernel
theorem c1748tllr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tllr.values = true := by
  decide +kernel
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094792435669) c1748tlll c1748tllr (by decide +kernel) c1748tlll_closed c1748tllr_closed
theorem c1748tlrl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlrl.values = true := by
  decide +kernel
theorem c1748tlrr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlrr.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417663550) c1748tlrl c1748tlrr (by decide +kernel) c1748tlrl_closed c1748tlrr_closed
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253043726293) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trll.values = true := by
  decide +kernel
theorem c1748trlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trlr.values = true := by
  decide +kernel
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252175506122) c1748trll c1748trlr (by decide +kernel) c1748trll_closed c1748trlr_closed
theorem c1748trrl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trrl.values = true := by
  decide +kernel
theorem c1748trrr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trrr.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702419716403) c1748trrl c1748trrr (by decide +kernel) c1748trrl_closed c1748trrr_closed
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507359318) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150421054) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 2828693217
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c303000c70f1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033ccc330c8c0ef03bcc3
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 2828773217
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cbff1cfc4ff100f40f1c3c70f000c00f000c43f1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff30c00fc03c0c3c30cccec038c0ef338cc3
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 7948661217
noncomputable def c1751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x37cf10fc70f10cc40f133c7f30ccc0f30f0c0030c0c0c300cc0031
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2ccc8c320cc8f3200c8ccdf3340cd0c3730dc337032
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1751tll c1751tlr
noncomputable def c1751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f383cecf3b0cefc380ce333b30ef03830ec03b3f23fc800e3038f0e
noncomputable def c1751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfff0f3c33f0fcc3c30ccc30f0c00f
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tll.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tlr.values = true := by
  decide +kernel
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trl.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trr.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 7948693217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3ccc33038f0e3f0f33203370323cc003030c033003c70f2
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 7948701217
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c80cdc0cb3323cc033100c0c300cc00f1
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30fc33c3cf330cfc33fc8c0e3c3b00f
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 7948709217
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332ccc80f100c0c303cc00cd
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3cfc33c380c3330c00f
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 7948717217
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c303030ccc3033703200c0c3003c4c0e
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 7948773217
noncomputable def c1756tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2689ae2b8a0000aebae2826862e2b8a02a26b8ae281889ae2b8a0000ab8ae280a862e2b8a0000000006000002e2b1800000ebac6018862e2b8a0
noncomputable def c1756tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a26003af40a86000ebd06218003af42686000ebd06226ebae282689baeb8a06218ebae2826863aeb8a02a26ebae280002800ebd0
noncomputable def c1756tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723226900640) c1756tlll c1756tllr
noncomputable def c1756tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x113445719b1015175c66c400001d7595015115c66c50c445719b10001758ca0400045715959a26003af4000000032810001158ca040005d71595
noncomputable def c1756tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44d175c573513445715cd015175c57350c45d715cd44d0075e6c405445715cd44d175c66c405401d79b14310075e6c50c445715cd
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152222960049) c1756tlrl c1756tlrr
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686177377232) c1756tll c1756tlr
noncomputable def c1756trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x545d7162e431175c58b8054457162e431115c58b9134457162e000a0001038002ae2b40e4310075d73513401d75cd01500000e08002baeb40e
noncomputable def c1756trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b8ad1198862e2b4469a18b8ad118a89ae2b446431000032e91340000cba0150075d8b90c401d762e44d0075d8b8a862e2b446
noncomputable def c1756trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182287730222) c1756trll c1756trlr
noncomputable def c1756trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa89800e45e62260039178a86000e45e6218003917a686000e45e2a26ebad119889baeb4462a18ebad1198863aeb4469a18ebad11a689baeb446
noncomputable def c1756trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44e80001d9d8898019a239a26006688d0ca00007676218006688e6860019a2301680001c7c0028007a232a18006688ca898019a23
noncomputable def c1756trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648250049630) c1756trrl c1756trrr
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298402886) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22550509005) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x75eeb8c571001cebad7158000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c1756t⟩
theorem c1756tlll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlll.values = true := by
  decide +kernel
theorem c1756tllr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tllr.values = true := by
  decide +kernel
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723226900640) c1756tlll c1756tllr (by decide +kernel) c1756tlll_closed c1756tllr_closed
theorem c1756tlrl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlrl.values = true := by
  decide +kernel
theorem c1756tlrr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlrr.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152222960049) c1756tlrl c1756tlrr (by decide +kernel) c1756tlrl_closed c1756tlrr_closed
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686177377232) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trll.values = true := by
  decide +kernel
theorem c1756trlr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trlr.values = true := by
  decide +kernel
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182287730222) c1756trll c1756trlr (by decide +kernel) c1756trll_closed c1756trlr_closed
theorem c1756trrl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trrl.values = true := by
  decide +kernel
theorem c1756trrr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trrr.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648250049630) c1756trrl c1756trrr (by decide +kernel) c1756trrl_closed c1756trrr_closed
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298402886) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22550509005) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 7948789217
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb032cccb0f23cc00f100c0c300cc00fd
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3f0f00f3c38cc30f0f30f
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 7948797217
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f7032ccc8f3000c0c300cc00f1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033cfc33c38cc30f0f00f
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 9228693217
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2f3cbc32cccbf3203c430d00c0c313cc7032
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f30fc33cccf330cfc3ffc8c0e3c3b00f
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 9228773217
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf40f3d0fcc400f100fc4c3310ccc4c031000c00cf00c0c4cf31
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc8f3f2cf3c8fcf2c0fcb30f23c3c8f032300cb3032c03cb0cf2
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0ccfc30f338c0c30c30cc30e33c38c00ecffc8fff20c03830ce
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcf0ff3cc3cf0cf3f0fcf0c33f0ccf3003f00cf3033f03cf
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 14348717217
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3cc0cf03c30cc0ec337032c3c403030c00f10334303
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 14348773217
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a1801deb20a860077ac8621801deb200005eab18000000000600b278000180649e00006000028077ac8
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1500000e080590003bbd4324000eef50c40ef58b10001558ca040000ef559501503bd62c51140ef58b1
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1762tll c1762tlr
noncomputable def c1762trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x622201dd158a8600774562a2201dd158002deab40e000a0001039886000040e8a1800010380540ef562e
noncomputable def c1762trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a18001e48ca8600079236218001e48d0c9000079f4310000d979114000365e01640001e7c0028007923
noncomputable def c1762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373104137302) c1762trl c1762trr
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152124978050) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7aac0018000), (unpackWindows 13 3 5 0x21920165144588895118a18c430a862228431002a00028000), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762trl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trl.values = true := by
  decide +kernel
theorem c1762trr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trr.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373104137302) c1762trl c1762trr (by decide +kernel) c1762trl_closed c1762trr_closed
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152124978050) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 14348781217
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03ff3380c3c038c0e333b0c3
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 20748661217
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cdffc400d0fc73f13fc40cd
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f380cec338cce003b00e00cb03230c8c0e
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffc30ccc33f3bfce030fcc3
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 20748693217
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20f37032ccc8ff000c033033c00f1
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcfc33038f0e330f03f
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
