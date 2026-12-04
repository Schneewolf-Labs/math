import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1932M : Machine 4 := unpackMachine4 12005357217
noncomputable def c1932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d5a000123ab56800048e9d5a000e096b568003825000a0001238000394628100010518a06ad480001800000000060005480001800000000ca040028003825
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cea383aaea75a8e0eaba2ceb073aaea75ac1ceabaad6b073aae8b3ab9ceaba9d6ae73aae8059c1ceaaa000a382a668059b9ceaaa016601c2aaab5ab9ceaba
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731687322) c1932tll c1932tlr
noncomputable def c1932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a01c1cdc002b9ce74f000001c145cb3a80707379d6a01c1cdc00039ca30300003828c0cb3a80036c29d6a01c2aeab5a8070abaad6a000db0800039ce517
noncomputable def c1932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d6a3839d5eb5a8e0e757ad6b0739d5c0598e0e7572cea3839d5c059c1ce7572ceb0739d5e75ab9ce7570166e739d5cb3ab9ce757ad6ae739d5e75ac1ce757
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740091727) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979245648570) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe0383a0e739ce1c14e7280018000), (unpackWindows 8 3 5 0xad6b3ad4b3a80b3ad5b3ab40028000), c1932t⟩
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  decide +kernel
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731687322) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740091727) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979245648570) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 12067437217
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f30f8fcd0008f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 12067597217
noncomputable def c1934tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000f0d40678f10dd80000000ca040030f10ea1019ea52b760067c14add8000000006000568000180f4da0000600067e20add8
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdda620a56d377c000e784dda294a56d376905295b40032b78ed9000ca56f0f4003415bc3d000d886f0f40034378ed9
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4117128821813) c1934tll c1934tlr
noncomputable def c1934trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd0559fd806ec15ba6201bb886e98800329567f6efa60001a3806e8078f4200018820c080006f16302000a0001a3806ea95ba62
noncomputable def c1934trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6e8f10b7b01baa52ad4c06ec14ab5301bb882ad4c0004378b1b00003c4100c00000788170000ade2c6cddf007884f
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908158966) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 951887922541) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc437056d4adc37856f001e0788620a8294a5280018000), (unpackWindows 6 3 5 0xddf00ddefa600180028000), c1934t⟩
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tll.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlr.values = true := by
  decide +kernel
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4117128821813) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trl.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trr.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908158966) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 951887922541) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 12067757217
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc3a32c8806b0074c32859c00016380005188302000a000163ad87000058e859c000e8b40000003281000a000e8b6ce58000180000000006000558000180c3960000602d870003a2d
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb42c01d24ecd6c007493b000001d185c06b0e9286200003a3100e10b007493bb4203a4a168d6c000375284203a4a16a10b0003752b42001d2d28d680074b4ab42c000dd48d680e9285a
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890693962) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a300018000), (unpackWindows 12 3 5 0x35b1685a10b00d635a168421085b0e859c00180028000), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890693962) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 12068237217
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cc3e3f340023cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 12069197217
noncomputable def c1937tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3b3b2840000003281eee60001434e538000281000000006000568000180ec5a0000603b138000281
noncomputable def c1937tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e7b47536e4f9e8154db9eefa05536e73d88003b35000f6753287bbe80008a9000a000ecd77d88003b35
noncomputable def c1937tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025330337) c1937tlll c1937tllr
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f2aa3bb4b3dd800aed2df76002bb4b3d8800068e0000ea20e08002800068e01f201dbaeb7d8800038229ca0000e0a2728000382eefa01db6e4f9ed9d4db9eefb67536e4f9e8076db93e7a000e36400059c8382
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4105671888313) c1937tll c1937tlr
noncomputable def c1937trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcf76000e76b3dd8eceed2df763b3bb4b7ddba8eed2df76aa3bb4807cba8eed2cf76ea3bb4807c8eceed2
noncomputable def c1937trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdf76002a93fbbe8076747cf76002a93c0003a8ea1f00003b3900c00051d4403000001d9c5cf9e8076747
noncomputable def c1937trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3839029688794) c1937trll c1937trlr
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdf763b3a9dc07c8ecea77cf763b3a9df3ddba8ea77df76aa3a9dc07cba8ea77df76ea3a9dc07caa8ea773e7b6751dbfbbed9d476f3e7b4751dbc003d9d47673e7a0551dbfbbe815476feefb4751dbf3ddaa8ea77
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025328999) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3564196392658) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b59d4a3a805507673a8e551c00280018000), (unpackWindows 14 3 5 0x3bbe9f3ddf779eec07cefb1cf63d89ce53800789ca53940028000), c1937t⟩
theorem c1937tlll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlll.values = true := by
  decide +kernel
theorem c1937tllr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tllr.values = true := by
  decide +kernel
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025330337) c1937tlll c1937tllr (by decide +kernel) c1937tlll_closed c1937tllr_closed
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4105671888313) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trll.values = true := by
  decide +kernel
theorem c1937trlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trlr.values = true := by
  decide +kernel
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3839029688794) c1937trll c1937trlr (by decide +kernel) c1937trll_closed c1937trlr_closed
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025328999) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3564196392658) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 12069357217
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f77800058e000e3932a88002800058e00012620e080004208382adde0001638002800392dadde000e4b6ef580001800000000060005580001800000000ca06f77800392d
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf5b8e50bc2adee3942f0af7bca10bc23d6f2842f0ab7bca10bc201ea3942f0ab7bc210bc2bdef0842f0807ac210bc2000f2842a8807a8072bb23d6f0842f0807aca10bc2
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008798370) c1938tll c1938tlr
noncomputable def c1938trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b7b807283fbdee01ca0fc000421081f0001084100c00000726173d6e01ca0feb7b80037cabdee000df2af7b8072bc23d6e01caf0ab7b8072bc23d6e000df280000e4c403
noncomputable def c1938trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b7b8e5085fbdee394217c07a8e5085fadef284217ef7bca1085f3d6e394217ef7bc21085f01eb284217cf5bc21085f000f284215c07ac21085fadef084217cf5bca1085f
noncomputable def c1938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008797783) c1938trl c1938trr
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982196162) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c87284a10842039300018000), (unpackWindows 9 3 5 0x5ef7adee7adc07adeefadde001c0028000), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008798370) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938trl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938trl.values = true := by
  decide +kernel
theorem c1938trr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938trr.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008797783) c1938trl c1938trr (by decide +kernel) c1938trl_closed c1938trr_closed
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982196162) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 12069997217
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cc3e3f340323cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 12070157217
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf80030fc803203c8c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 12323597217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cdcc00bc00dfccc400f10c337f0310ccc4c031000c0f030f00c4f331
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3ffc33cf0ccfc3300c3ff033030cc303e3c30bf0c23c0cc3c33
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 12323757217
noncomputable def c1942tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31870003925000e01caea4f770003925bc5a000e4971168003925be1c000e4970e480001800000000ca062d48000180000000006000548000180bb9200006000028003925
noncomputable def c1942tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc622aa2af44002800048e3de2aa2af46378aa8abd1be22aa2af46f888e4abd1c622392af44f788e4abd1be22000db2718880036c98de2392af44003aa8abd1
noncomputable def c1942tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063138637513) c1942tlll c1942tllr
noncomputable def c1942tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc46f25530aaf8c4954c2ac63001cb0a807bc954c2abc6f25530aaf1b8072c2ac46e01cb0aaf87000048ec45a0001238f77000048ec61c000123af8c0072c2a
noncomputable def c1942tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc630392b148f7c2a8ac52c630000dd28f7c0e4ac528df0392b14b18c5154c2a01ee000dd2b11bd154c2a01ef45530aaf1bd154c2abe3145530aa37c000374a
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404912217130) c1942tlrl c1942tlrr
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235855205518) c1942tll c1942tlr
noncomputable def c1942trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237c00728bbbe3001ca2ec07b80728bbbe2201c94df18880725373df001ca2ec0002a8aa1f3de201c94dc0005154383c630aa2b1480000e4a383000001c945e3788072537
noncomputable def c1942trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3df0aa2a91e37c2a8aa4701eeaa2a91ef1baa8aa47c46eaa2a91e37c0e4aa47be30392a91f11b8e4aa4701ee392a91ef1b8e4aa473df0392a91f18c0e4aa47
noncomputable def c1942trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404835793083) c1942trll c1942trlr
noncomputable def c1942trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc623455157c07bc9548e33de3455157e378d15455fbe23455157ef88c95455fc623255157cf78c95455fc630aa2a91c003c95455f8de3255157c003d15455f
noncomputable def c1942trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe31455238f18c51548e3c46f455238cf7c51548e38df1455238f18c49548e301ef455238e37c49548e3c46f255238cf7c49548e3be31255238ef1bd1548e3
noncomputable def c1942trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237274274019) c1942trrl c1942trrr
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267440978503) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438512290898) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x145524aa0072551439280018000), (unpackWindows 19 3 5 0x18c62f8c46f83df188def1b80f7c6237c463789ef1c61d7c38f77622dbc5a001c0028000), c1942t⟩
theorem c1942tlll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlll.values = true := by
  decide +kernel
theorem c1942tllr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tllr.values = true := by
  decide +kernel
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063138637513) c1942tlll c1942tllr (by decide +kernel) c1942tlll_closed c1942tllr_closed
theorem c1942tlrl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlrl.values = true := by
  decide +kernel
theorem c1942tlrr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlrr.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404912217130) c1942tlrl c1942tlrr (by decide +kernel) c1942tlrl_closed c1942tlrr_closed
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235855205518) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trll.values = true := by
  decide +kernel
theorem c1942trlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trlr.values = true := by
  decide +kernel
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404835793083) c1942trll c1942trlr (by decide +kernel) c1942trll_closed c1942trlr_closed
theorem c1942trrl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trrl.values = true := by
  decide +kernel
theorem c1942trrr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trrr.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237274274019) c1942trrl c1942trrr (by decide +kernel) c1942trrl_closed c1942trrr_closed
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267440978503) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438512290898) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 12323917217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf002fc00800f10c33730cdfc0c43331000c0f030cc0c7f331
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0c3cfc33ff0cfc00f3c0cff033fc308303ef00cc0c33
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 12324397217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f3103c4c0df3c3ff000c3c30fcc0c31
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e00cc00ff30bfc23f37c02fc08c3e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 12324557217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c4f3103c7cf000c3c30fcc3ff0
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e00cffc2f00bf02f308c3e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 12324717217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34f3103c4ccdf3c3ff000c3c30fcc0c31
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30f30f8f3efc0bcc2ff08033
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 12325197217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032003c7f00d0c337f031000c0f0300c0c43331
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c03cf00ffc03c0c333c3c8303e000cc000f
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 12325357217
noncomputable def c1948tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048e3d5a0001238003b9caac9bdda000e0940038070aa9000f072ab240000003281000a000e096ad48000180000000006000548000180bb520000600f568003825
noncomputable def c1948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee383aeeaf7b8e0ebbaadef073aeeaf7bc1cebba3d6e383aeeab7bb9cebbabdeee73aee807a8e0ebaa01eae73aea807ac1cebaa3d6ee73aee8f5bc1cebba
noncomputable def c1948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261625009294) c1948tll c1948tlr
noncomputable def c1948trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b7b8070737bdee01c1cdc00041ca91f000001c145c00039ca91f01ea01c1cdef7b80036c200003828e0c07a80036c2adee01c2eeaf7b8070bbaadee000db080003952383
noncomputable def c1948trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee3839d7ef7b8e0e75fadef0739d7ef7bc1ce75f3d6e3839d7ef7bb9ce75f01eb0739d7cf5bb9ce75f000e383955c07ab9ce75fadeee739d7cf5bc1ce75f
noncomputable def c1948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000138071) c1948trl c1948trr
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055354457018) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe0383a0e739ce8394e7280018000), (unpackWindows 9 3 5 0x5ef7adee7adc07adeed3d5a001c0028000), c1948t⟩
theorem c1948tll_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tll.values = true := by
  decide +kernel
theorem c1948tlr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tlr.values = true := by
  decide +kernel
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261625009294) c1948tll c1948tlr (by decide +kernel) c1948tll_closed c1948tlr_closed
theorem c1948trl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trl.values = true := by
  decide +kernel
theorem c1948trr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trr.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000138071) c1948trl c1948trr (by decide +kernel) c1948trl_closed c1948trr_closed
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055354457018) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 12325517217
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032003c430cd3c0cbf031000c0f0300c0c43331
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c03cf00ffc03c0c330c0f80033fc0cc000f
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 12325997217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c4f3103c7cf000c3c30fcc3ff0
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e00cfff2f0cbf32f3c8c3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 12326317217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34f3103c4ccdf3c3ff000c3c30fcc0c31
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333cc3efccbcf2ffc8f3e
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 12387597217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0b30cd0cc08f302303c7c0f1000c0f030003c430cd
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30fff0cc030f30c3f3c33cc0f80c330f0ccfc33
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 12387757217
noncomputable def c1953tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd0c33400cdc0334c0cd3c0c000f1000c03030cc0c300f1
noncomputable def c1953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c2c00f830c2cc308f0c2fcc08c0c20cc0b33023cc0bc0c2
noncomputable def c1953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1953tll c1953tlr
noncomputable def c1953trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3300ccc3c33cf0ccfc33c30cccc33f00f8303e030cfcc33
noncomputable def c1953trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3c030fc0c3cc30fcccccf33330ccfc3330cccff333
noncomputable def c1953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1953trl c1953trr
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1953t⟩
theorem c1953tll_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tll.values = true := by
  decide +kernel
theorem c1953tlr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tlr.values = true := by
  decide +kernel
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1953tll c1953tlr (by decide +kernel) c1953tll_closed c1953tlr_closed
theorem c1953trl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953trl.values = true := by
  decide +kernel
theorem c1953trr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953trr.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1953trl c1953trr (by decide +kernel) c1953trl_closed c1953trr_closed
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 12387917217
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f8f302fcc08303e0c33730cd000c0f030003c43302
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff03cc030f30c3ffc330f0cf3c333f0ccc0f3
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 12389037217
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f30f8c323cc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 12389197217
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee382aae6b76800382501eea72aae6f5ba9caab90000000ca040028003825000000006000548000180bb520000600f768003825
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01c2eaab7ab94ebaa3deb053aeaab7ac14ebaa3dda000123ab76800048e01ee000db06f5b80036c1000a0001238f7ab94ebaa
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254391974585) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6e01c14dc000394e91f0001053a47c07b807053700003828e0c00029d2383adea01c2ea8003b94ebca000f053af280000070517
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7a8e0a75fadeaa729d7c0038e0a75f3dea3829d7c003a9ca75fbd6ee53955c07bc14e557bd6f053955cf7aa9ca75f
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33211868503) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063675956138) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c20a7394e1c14a7280018000), (unpackWindows 9 3 5 0x5eb701ef5bd4f7ad6ed3dda001c0028000), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254391974585) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33211868503) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063675956138) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 12389357217
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b56800048e000e01c2aaab568003825000a0001238f56800048e0000000ca040028003825000000006000548000180ab520000600f568003825
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a8070aba01ea000db08f5a8e0eabaad6a383aae8f5a8070aba3d6b073aaeab5ac1ceaba3d6ae73aaeab5ab9ceaba01eb073aae807a8e0eaba
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32943958714) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a8070737000ee739d5c00041ce91f01ea01c1cdcf5a80707370000e748e0c0000070517000ee73ab28003c1ceaca00003828e0c00039ce91f
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a3839d5c0038e0e75701ea3839d5cf5a8e0e75701eb0739d5cf5ac1ce7573d6ae739d5eb5ab9ce757000f0739d5eb5ac1ce757
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32943957847) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230922434) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x380e0e839ce7380018000), (unpackWindows 8 3 5 0xad6a7ad407ad6ad3d5a001c0028000), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32943958714) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32943957847) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230922434) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 12389517217
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd5a000123af568003825000a0001238f56800048e0000000ca040028003825000000006000548000180ab520000600f568003825
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12748e0cf5b8070acabd6e01c2b280000e0a383000f093ab28f5bc24eaca000ee93ab28f5bba4eacabd6ee93ab2af5bc24eaca
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939985578) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadea000db0c07a8e12bbbadea384aeec07a80036c3adea01c24dc07ac9d2bbb0000e93a47c000424e91f01ea01c24deb7ac9d2bbb
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ac24e95f01eae93a57eb7aba4e95f01eb093a57cf5b8e127573d6f2749d5ef5bc9d2757000e3849d5ef5b8e12757
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016932183) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 460055) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x384a4e90070849ce9380018000), (unpackWindows 9 3 5 0x5eb73d6f5bd407adead3d5a001c0028000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939985578) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016932183) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 460055) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 12579277357
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3ccfe3ff80333f34c3e3034f0d3334f3e
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 12579277377
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f8ffe00ccc3e0fc4ccd3f34f3e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 12579277577
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f8ffe00ccc3e0fc4ccd3f34f3e
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 12643277217
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30f3f34c3e3cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 12707597217
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf80330308ccd3f34c3e0037ff003c7f3000c3c30f3c030d
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 12707757217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e00cc33300f8c3e0f34fcd030833e
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 12707917217
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3cf80c230f80333337ff003c7f3000c3c30f3c0fcd
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 12708237217
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f30f8fcd0308f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 12708397217
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e00ccfc23f340c23308c3e
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 12708557217
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf803303080020c08c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 12708717217
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf80c230f80333337ff003c7f3000c3c30f3c0fcd
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 12709197217
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c033003cc3e3f340f23cf8f0d03c4c0df3c0030f0c3f30ffc0ccd
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 12709357217
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3cc3e3f340f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 12709517217
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c03330f8f3e003cfcd03c4ccdf3c0030f0c3f30ffc00f2
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 12710157217
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f30f80f20fc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 12710317217
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc3f330f80f20fc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 14179277257
noncomputable def c1975tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x5dd8ef786e1763bde001837635065b003b1d0fdc00ec746e400044837900011200000000c0052c00030065b0000c0003400dd48
noncomputable def c1975tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3eb0dd8f00fddd8f2bc65bbe3caf0fdef8f2bc6e1003768378400dda0017be3bde1b86f8ef78de1be3bde196dd8f2bc
noncomputable def c1975tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238468788088) c1975tlll c1975tllr
noncomputable def c1975tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xdec00020377923be7d00000031405bb000080d6e40dd9f437903767d00068ef8f00fae3be3c066b8ef8f01b923be7d0
noncomputable def c1975tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3f78efc21596c3770853f70ddc21596e3bf0850008efc175b6400e86d000be33c6401400d22d0000dd50d776400e86d
noncomputable def c1975tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30986009) c1975tlrl c1975tlrr
noncomputable def c1975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 110263493568) c1975tll c1975tlr
noncomputable def c1975trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x3dd8dead6d97637ab4fddd9d99165bbe76644fdef9d99165b0116644fdc045991df20ddd235bca3bf48ddf28efd23596dd9d991
noncomputable def c1975trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xdd90dd6e7803c37778e00f8efde39b64375b9e0050002c39b64001b4600fbe37ab5b66f8deaddd9be37ab7764001b46
noncomputable def c1975trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 237931912877) c1975trll c1975trlr
noncomputable def c1975trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6d9770adbcfde37a16765b0e8859cfdc3a21670000d2345c00237973fdd98ef6e78001d50603000bf0180d96e37a167
noncomputable def c1975trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xfbf0af7d96efd24cb3f7bf4932c03ddc2bdf3f700892cd96ddd24cb6d9bf0adbf766fc2b6f65b00892ccfdddd24cb
noncomputable def c1975trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 237932129135) c1975trrl c1975trrr
noncomputable def c1975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 117679315870) c1975trl c1975trr
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 119323194509) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x8efbe37630dd003000), (unpackWindows 7 2 6 0x3f765bdd96d900f005000), c1975t⟩
theorem c1975tlll_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tlll.values = true := by
  decide +kernel
theorem c1975tllr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tllr.values = true := by
  decide +kernel
theorem c1975tll_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238468788088) c1975tlll c1975tllr (by decide +kernel) c1975tlll_closed c1975tllr_closed
theorem c1975tlrl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tlrl.values = true := by
  decide +kernel
theorem c1975tlrr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tlrr.values = true := by
  decide +kernel
theorem c1975tlr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30986009) c1975tlrl c1975tlrr (by decide +kernel) c1975tlrl_closed c1975tlrr_closed
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 110263493568) c1975tll c1975tlr (by decide +kernel) c1975tll_closed c1975tlr_closed
theorem c1975trll_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trll.values = true := by
  decide +kernel
theorem c1975trlr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trlr.values = true := by
  decide +kernel
theorem c1975trl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 237931912877) c1975trll c1975trlr (by decide +kernel) c1975trll_closed c1975trlr_closed
theorem c1975trrl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trrl.values = true := by
  decide +kernel
theorem c1975trrr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trrr.values = true := by
  decide +kernel
theorem c1975trr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 237932129135) c1975trrl c1975trrr (by decide +kernel) c1975trrl_closed c1975trrr_closed
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 117679315870) c1975trl c1975trr (by decide +kernel) c1975trl_closed c1975trr_closed
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 119323194509) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 14179277457
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc003f00cfc0f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f103fc7f00d3c3f0f3fc0ffc0fff0fffc0fffc
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f83fcd3ff37ffcd3cf37f3cdfc33403cd0cf340fcd
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3ccfc0f3f0fcfc033f0fff80f033c0fc333f
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 14179277477
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x29ac00e35c0135db9582985b95b50a610d76d40d85b95b5036b0038d72b7c00d7380060d775023240003000000000c0052400030000b0035ce0d8435db50
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2b8c00ce250000d740b4002574d190000031404001774d190050033894dae56e994a6b95ba650dad76e99401395b9582b7e56e560a6b5dba650019b95d98
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186788537696) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2ba5b96b6e00d0d7addab8c00090eae995b621401400090eae90d7adb803576d885ae95db6214dadb9547d36b0d751f69ac35d47da6b6e551f403656d885
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd95486beba65521afa6b6d87e9c0357521afae95d486bcdac339f8fa6b0ce7e3c000338b170005d0180c0025986030006d84cdcdadb61fa7
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 901344118) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 28927565) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6e595b5db0d7003000), (unpackWindows 7 2 6 0xa6b36bae9ae300d005000), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186788537696) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 901344118) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 28927565) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 14243277237
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c73ccc333ccc0f33fcc
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3f37fcd30f83cdcfc4ccdf3373cd
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf033ff8303cc0ff03
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 14243277337
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c0030c0cf033cf03fc3f3000c3c3033c3ff0
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33f3cf8cfe3ff83cd3f343f1ff300f13334c3e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 14243277357
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcffe3cf8cfe0c0c3cd3f340cd3034f0d3334c3e
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 14243277377
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f8ffe0c0cc3e33343cd3f34f3e
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 14243277397
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f30f8cfe33343cd3f34ffe
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 14243277437
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7c3cf3f3ffcf3c0ff000c3c3033c3ff0
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffe0c0c33fff34c3ef3343cd3f34cfe
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 14243277537
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f8ffe0c0c3cd03c43f13334c3e
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 14243277557
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcfff0ff000c3c3033c3c3c
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcffe0c0cc3e33343cd3f34cfe
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 14243277577
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcffe0c0cc3e33343cd33f80f1f3f3ffc3fc0030f0c0cf0f0f03f1
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 14243277597
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f3ffc03c4ff000c3c3033c3c3c
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fcffe0f34c3e33f8303
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 14307597217
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdc3c400d3334031c0c4cf000c3c303fc00f1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff303c00c3033c0f3c230fb0c230080c20f08003
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 14308237217
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0c0c3c20f34fcd0308c3e
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 14309197217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f13034cf000c0c30f0c0ff0
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc3f20f34fcd03c8c3e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 14310157217
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33f03c83f230f80f13334cf000c3c303fc03cd
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 14499277217
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf83033f34ccd0f34c3effc3cf03fc3f3000c3c3033c00f1
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 14565037217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c3c30fcc3cf0
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0c0cf320f34fcd30c8c3e
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 14565517217
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd03c7ff000c4c0df3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cffcc30c0ff03ff0cc3e3cf8c320f34fcd3ccbc03
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 14627437217
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0c0c00233343cd3f34c3e
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 14627597217
noncomputable def c1996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c1996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd33034c30d33c3400f10f3c0033103cc4c00d
noncomputable def c1996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1996tll c1996tlr
noncomputable def c1996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c20300830c20f3083ccd0c3340ccd3333403cd
noncomputable def c1996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00c0c330303c0c30030c0f80c3e0f0f83c03
noncomputable def c1996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1996trl c1996trr
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1996t⟩
theorem c1996tll_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tll.values = true := by
  decide +kernel
theorem c1996tlr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tlr.values = true := by
  decide +kernel
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1996tll c1996tlr (by decide +kernel) c1996tll_closed c1996tlr_closed
theorem c1996trl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trl.values = true := by
  decide +kernel
theorem c1996trr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trr.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1996trl c1996trr (by decide +kernel) c1996trl_closed c1996trr_closed
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 14628237217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0c0c0020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
