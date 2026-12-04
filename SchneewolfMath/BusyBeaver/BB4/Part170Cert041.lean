import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2958M : Machine 4 := unpackMachine4 3599597217
noncomputable def c2958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000c48ca05547cd979a8551e0026701eaa0000281000a765e6a15479d979a8000000006000004d89180000a00266a0002cd979a8
noncomputable def c2958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eaa013363d2aa8cbcd8f4aaa32f37b17aa8cbcdec4aaa013363d7aa8001dec4aaa01337b17aa8001d85400001336150000cbcd855eaa01337b1
noncomputable def c2958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732828825109) c2958tll c2958tlr
noncomputable def c2958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x266c483000179b120d547cd9754e0154000120e8f80000483551e0002079547800954e550a0000e08002800050e000b36254395479d9754e
noncomputable def c2958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28f5266ca5fa3d579b297c0555e6cbd3a3d579b2f4e8f500eca5fa3d403b2f4c055266cbd3015499b289c0555e6ca27015403b2f4e8f5266cbd3
noncomputable def c2958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814545758759) c2958trl c2958trr
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107271755325) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1365cecbb2f3026779b133600ec9b1200240038000), (unpackWindows 7 3 5 0xf550aaa2a8fa3d402a80028000), c2958t⟩
theorem c2958tll_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tll.values = true := by
  decide +kernel
theorem c2958tlr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlr.values = true := by
  decide +kernel
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732828825109) c2958tll c2958tlr (by decide +kernel) c2958tll_closed c2958tlr_closed
theorem c2958trl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trl.values = true := by
  decide +kernel
theorem c2958trr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trr.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814545758759) c2958trl c2958trr (by decide +kernel) c2958trl_closed c2958trr_closed
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107271755325) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 3599757217
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x748a0000e0956280003820000c48ca0400001356152aac04d62c6ce900002818aac0000a040028009aa800000000600000558918093a40000a040000003281
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb4540002c9c05526acb2700009ab120dd27000091f559c000247e2ab000771655a2002555ace90007716000b562543a4e900077162aac001dc580550000483
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 11 3 5 0x11558aab59d293a4ab455673a4eb45402a80028000), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 3599917217
noncomputable def c2960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc48ca040000135615bdd409777822ac00002810000000ca07115025dde02dd409777800028009aa800000000600000558918001540977782375025dde0
noncomputable def c2960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1582800038256220000e0af7bcbbbba92ab004d62c6eac00008c9c46f2eeeea4b7bcbbbba9000b2eeeea5588cbbbba9016f2eeeea637bcbbbba9
noncomputable def c2960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479347800349) c2960tll c2960tlr
noncomputable def c2960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaac00077178ab0001dc5ef7b825d56e0154000120c00026ac483c46e09755b8b7b825d56e000b56254395888009556016e09755ba37b825d56e
noncomputable def c2960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23750012c77bdd4004b1de2ac0007747bab0001dd1cb750012c778ab0004baeeeac0012ebbc454000309c05526acc272ab0004baecaac0007747
noncomputable def c2960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207266858775) c2960trl c2960trr
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x97409a80124d5956240048000), (unpackWindows 16 3 5 0xbab11560aac5ef78dee5bdf11b80b756237baa37516eac45402a80028000), c2960t⟩
theorem c2960tll_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tll.values = true := by
  decide +kernel
theorem c2960tlr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tlr.values = true := by
  decide +kernel
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479347800349) c2960tll c2960tlr (by decide +kernel) c2960tll_closed c2960tlr_closed
theorem c2960trl_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960trl.values = true := by
  decide +kernel
theorem c2960trr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960trr.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207266858775) c2960trl c2960trr (by decide +kernel) c2960trl_closed c2960trr_closed
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 4877197217
noncomputable def c2961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x814c0000a059a800002812dd80c4fba2f760313ee8314c0000a04b762553ee8bdd8954fba00028009ab00000000060000055c91800158954fba00560313ee8
noncomputable def c2961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7be27dbb1bdef89f6ec6f7baa7dbb1000b89f6ec405be27dbb1000aa9f6ec405baa7dbb10000e48ca04000013571566a00003094b7baa7dbb1
noncomputable def c2961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2961tll c2961tlr
noncomputable def c2961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e0c4d9d8b7b8313676016e954d9d8b7ba553676bdee954d9daecd000982a2b3404d60e8002800060e298a0000c0b5028000302000b572583aecd0000862
noncomputable def c2961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb760018d4fbdd8006353eecd00189c32dd804ab53ef76012ad4f2b3404aa70eecd012a9c30158000120c00026ae48301589abb49cacd00189c3
noncomputable def c2961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262970410614) c2961trl c2961trr
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763084113237) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x18026a0c4d2a9a6ae025557240048000), (unpackWindows 15 3 5 0x17668acd5ef72dee02dd9a85eec2dd802b205318a6d40a53140028000), c2961t⟩
theorem c2961tll_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tll.values = true := by
  decide +kernel
theorem c2961tlr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tlr.values = true := by
  decide +kernel
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2961tll c2961tlr (by decide +kernel) c2961tll_closed c2961tlr_closed
theorem c2961trl_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961trl.values = true := by
  decide +kernel
theorem c2961trr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961trr.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262970410614) c2961trl c2961trr (by decide +kernel) c2961trl_closed c2961trr_closed
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763084113237) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 4877357217
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15230000302000004c5854c630000302918c0000c080000003281000000006000004589180000a00262a00003123281
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15498b249c000262c4839394000249d5270009546000a0001438002c58950e2aa404c5cc80550000483
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969510941442) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1ca91552549d27280552a46918c63180028000), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969510941442) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 4877517217
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x86d404cf7876ac0000302015404cf7840000135715562004d76c55b50133de10000000ca040028009aa8c4180026b60aac00099980000000060000055c9180dab000266600003923281
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1549abb09d588000965756d4000309e0cb000048300009ab920e1b50000c27560c000120f6ad800954ec4360025558aac013583a000b572543b1060000b262ab600255380550000483
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5d57240048000), (unpackWindows 12 3 5 0xc437b56caaded582ab0ac43106436a56d402a80028000), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 4877837217
noncomputable def c2964tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c00cf00ffc0cf30000c0c03003cc030f0
noncomputable def c2964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020cf340fcd0ff3403f10c3c40cf10f3c403cd
noncomputable def c2964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2964tll c2964tlr
noncomputable def c2964trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0fc38ff0e0c338300ec0f080fc2c3f08f00e
noncomputable def c2964trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff3fccc00f03c3fc3f3f00cc0f3330fcccff3
noncomputable def c2964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2964trl c2964trr
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2964t⟩
theorem c2964tll_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tll.values = true := by
  decide +kernel
theorem c2964tlr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tlr.values = true := by
  decide +kernel
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2964tll c2964tlr (by decide +kernel) c2964tll_closed c2964tlr_closed
theorem c2964trl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trl.values = true := by
  decide +kernel
theorem c2964trr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trr.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2964trl c2964trr (by decide +kernel) c2964trl_closed c2964trr_closed
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 4878157217
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f02330083c020c00b00023000b0c0200fc43cf0003c430f0000c000f0033c003cd
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f3003ccc0f03ccc0c33330cccf33000cc30ce0f338300ec0f08000e0f038c033
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 4878317217
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000803f100f343cf0000c030f0033c000f1
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3ccf333003cc0330c03830ce0f3380f33
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 4878797217
noncomputable def c2967tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31288000b256622002555400000032810000e48ca040000135715394e0000a0625380002810000000060000055c9180000a0026ac25288000281
noncomputable def c2967tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacc012a9476624005a51c056000048300009ab920c05626aec27662400262a8acc01358ba944a0000e08002800060e000b572583b12900008da
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 717930627970) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5d57240048000), (unpackWindows 11 3 5 0x5661989625294a202b22539ca7944a53940028000), c2967t⟩
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tl.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tr.values = true := by
  decide +kernel
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 717930627970) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 4878957217
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15238000382000004c5854e73800038291ce0000e080000003281000000006000004589180000a00262a00003123281
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15498b249c000262c48393d4000249d5278009546000a0001438002c58950e2aa404c5ec80550000483
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106949895042) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1ea91552549f27a80552a4791ce739c0028000), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106949895042) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 4879437217
noncomputable def c2969tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad54001f3015050007cd8015499bf360b550007cc0000000006000004d89180000a00266a21550007cc0
noncomputable def c2969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb37e6aa615a80f9aa9ad6a03e6aa550a80f9aa9000004cd856aa800f9aa9016a03e6aa4b5a80f9aa9
noncomputable def c2969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c2969tll c2969tlr
noncomputable def c2969trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x856a001d59950a80075662d6a001d598aab01337b282ac0000e08002800050e000b362543aaa8000954e
noncomputable def c2969trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5404ce0fd5050000b27015499b2c9e155000081f016a99bd5980550000483000099b120eb55000081f
noncomputable def c2969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230938470) c2969trl c2969trr
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cd337a66c9b1200240038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c2969t⟩
theorem c2969tll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tll.values = true := by
  decide +kernel
theorem c2969tlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlr.values = true := by
  decide +kernel
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c2969tll c2969tlr (by decide +kernel) c2969tll_closed c2969tlr_closed
theorem c2969trl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trl.values = true := by
  decide +kernel
theorem c2969trr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trr.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230938470) c2969trl c2969trr (by decide +kernel) c2969trl_closed c2969trr_closed
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 4879757217
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x292a00fdcaa000b762543800047b971600019ee4e0800064e73820001dc9ce08002800050ea2b40000e080003123281000004dd8540028009ba8000000006000005d891800000000ca040001ce7382
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x75e3da6701549bb349dd490137a4700009bb120c0ea26f19760154000120e5450000d279514001fba800767b9ed2a4a800255780ea773dcca2ab404de2c8000773dcba75247ee7b4805526f1eea
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769907882) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1dcf6f1e80fdcf727ee409ba6f14dd97624004f727c9ce739c0038000), (unpackWindows 8 3 5 0xa4a80751d49000e951402a80028000), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769907882) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 4879917217
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c803f100f340fcd0cfc03ff0000c030f0033c000f1
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc0f333fccc00f0f338c033c3fc8300e0c3380f33
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 6156877217
noncomputable def c2972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069940007bd04514001ef400541e2fbd02cd0001ef427340007bd0000000006000004587180000a001e2833340007bd0
noncomputable def c2972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x268a00f7ca9a66603de68514c80f79a1000b17de68673980f79a1000003c585405980f79a12ce603de68733980f79a1
noncomputable def c2972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51262081) c2972tll c2972tlr
noncomputable def c2972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca280000e0c0599e2f45e01500000e0e68a0000383cce6001d17a999800745e000b161d038b39800745e9ce6001d17914c800745e
noncomputable def c2972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x268a0007547015078b287ca8a00f17b32cd003c68fe9940000a1f000078b0e0e7340000a1fccd0000287d1450000a1f
noncomputable def c2972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097859) c2972trl c2972trr
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x789e2f3c59161c0038000), (unpackWindows 15 3 5 0x8a6668a5333cce739ccb3980b345154ca33344e682cd002a00028000), c2972t⟩
theorem c2972tll_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tll.values = true := by
  decide +kernel
theorem c2972tlr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tlr.values = true := by
  decide +kernel
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51262081) c2972tll c2972tlr (by decide +kernel) c2972tll_closed c2972tlr_closed
theorem c2972trl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trl.values = true := by
  decide +kernel
theorem c2972trr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trr.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097859) c2972trl c2972trr (by decide +kernel) c2972trl_closed c2972trr_closed
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 8716877217
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd30380f10fc40cd03c0cf000c0c303cc0ff0
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333338fcec0cf0f3
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 9997197217
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x276780149a9000b16526a400000032810000c48ca040000131615314c0000a06c530000281000000006000004589180000a00262a1f3b0000281
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cf50000a27015498b289c059a62cb520154000120c000262c483000b162543a7678009546298a0000c0a7628000302000a000143acf98000b52
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771753187249) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf9d8b3b59f301673b3ec5318a69d8a53140028000), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771753187249) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 9997357217
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c6300003029d8c0000c0a76700149a9000b16526a4c6300003020000000ca040003123281000000006000004589180000a00262a00000131615
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15498b289c0550000483000098b120ece50000a279d9c002551ace98000b52000a0001438002c58950e2cec04c5cc8059a62cb52
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008702518018) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1d3b1676b3a602ce7674ec6b18c63180028000), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008702518018) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 9997517217
noncomputable def c2976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc403130c7c31f3c0ff000c00f033c3ff0
noncomputable def c2976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bfcd300bc02f0343cd0fc400d3034fcd
noncomputable def c2976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2976tll c2976tlr
noncomputable def c2976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3cc033c0cc3333c38ccef30bfc23038fce
noncomputable def c2976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cff03c30f003f00f303f30f
noncomputable def c2976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2976trl c2976trr
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2976t⟩
theorem c2976tll_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tll.values = true := by
  decide +kernel
theorem c2976tlr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tlr.values = true := by
  decide +kernel
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2976tll c2976tlr (by decide +kernel) c2976tll_closed c2976tlr_closed
theorem c2976trl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976trl.values = true := by
  decide +kernel
theorem c2976trr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976trr.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2976trl c2976trr (by decide +kernel) c2976trl_closed c2976trr_closed
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 9997997217
noncomputable def c2977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4ff000c00f033c0031
noncomputable def c2977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c083cd0034c0d3c34c02
noncomputable def c2977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2977tll c2977tlr
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c00fc3cf3f3c03c33300cf033333bfc23038f0e3f3b333
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2977t⟩
theorem c2977tll_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tll.values = true := by
  decide +kernel
theorem c2977tlr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tlr.values = true := by
  decide +kernel
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2977tll c2977tlr (by decide +kernel) c2977tll_closed c2977tlr_closed
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 9998157217
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc2ff0bc020fc43cdfc08c313cc4cf000c00f03fc00f1
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c333ccccfce3c38ccec0cf0f3
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 9998317217
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef30bfc2f00800d0f37f0203c4c313cc4cf000c00f03fc03f1
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfcc3f00f303cf0fc3cc333cccc0333338fcec0cf3f3
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 9998637217
noncomputable def c2980tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c030f0fc3c00cf0fccc3ff30000c3f030ff0c000f0
noncomputable def c2980tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf340c0d3c334fccd0f0c400f1fcfc3fff00c0c403f1
noncomputable def c2980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c2980tll c2980tlr
noncomputable def c2980trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0e0c3383cce3ccc8ff323ff34f0323f0c8300e
noncomputable def c2980trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc30f0cc3ccf0f33cccc00f330ccc33303ccccc0f
noncomputable def c2980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2980trl c2980trr
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2980t⟩
theorem c2980tll_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tll.values = true := by
  decide +kernel
theorem c2980tlr_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tlr.values = true := by
  decide +kernel
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c2980tll c2980tlr (by decide +kernel) c2980tll_closed c2980tlr_closed
theorem c2980trl_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980trl.values = true := by
  decide +kernel
theorem c2980trr_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980trr.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2980trl c2980trr (by decide +kernel) c2980trl_closed c2980trr_closed
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 9998797217
noncomputable def c2981tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f3c4f3130c7c31fcc4ff0ffc0cf000c00f0f3c0031
noncomputable def c2981tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8f323f37fcd30cbf0df334c0dffc400df0343cd
noncomputable def c2981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2981tll c2981tlr
noncomputable def c2981trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30330ccffcef338fce00ccf0efc38c0ef3cbff2f038cce
noncomputable def c2981trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcc3cf0ffc3cc0ff03c00fc3cf3f3c03c30f
noncomputable def c2981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2981trl c2981trr
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2981t⟩
theorem c2981tll_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tll.values = true := by
  decide +kernel
theorem c2981tlr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tlr.values = true := by
  decide +kernel
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2981tll c2981tlr (by decide +kernel) c2981tll_closed c2981tlr_closed
theorem c2981trl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981trl.values = true := by
  decide +kernel
theorem c2981trr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981trr.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2981trl c2981trr (by decide +kernel) c2981trl_closed c2981trr_closed
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 9998957217
noncomputable def c2982tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f130c7c313cc4ff0ffc0cf000c00f0f3c0031
noncomputable def c2982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f320f34fcd0034c0df037fcd
noncomputable def c2982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2982tll c2982tlr
noncomputable def c2982trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333ff38033c0ccccef338f0e303bc0efc38fce
noncomputable def c2982trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f30f3c3ff0f303fc0fcfcc00fc03c30f
noncomputable def c2982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2982trl c2982trr
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2982t⟩
theorem c2982tll_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tll.values = true := by
  decide +kernel
theorem c2982tlr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tlr.values = true := by
  decide +kernel
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2982tll c2982tlr (by decide +kernel) c2982tll_closed c2982tlr_closed
theorem c2982trl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982trl.values = true := by
  decide +kernel
theorem c2982trr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982trr.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2982trl c2982trr (by decide +kernel) c2982trl_closed c2982trr_closed
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 9999597217
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8c32f0c83cd0334ccd3f340f130c4f313fc003003c0cf000c43f1
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f00fc3cf3f30c3c3333f3b0333c3bcf2ffc8c0e333b333
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 9999757217
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc320fc43cdfcc8c313cc4cf000c00f03fc00f1
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c333ccccfce3c38ccec0cf0f3
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 9999917217
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef3cbff2f0c830d0f37f3203c4c313cc4cf000c00f03fc03f1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfc3cc333cccc0333338fcec0cf3f3
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 11277037217
noncomputable def c2986tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c33f0ccc00f000c30300cc30f0
noncomputable def c2986tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008fcdff340023fc7ff133c7cf10fc43cd
noncomputable def c2986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2986tll c2986tlr
noncomputable def c2986trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00ccccef338fcef038f0efc0800e303bf0e
noncomputable def c2986trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f30f3c3ff0fcfcf00f0ccf333c3cc30f
noncomputable def c2986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2986trl c2986trr
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2986t⟩
theorem c2986tll_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tll.values = true := by
  decide +kernel
theorem c2986tlr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tlr.values = true := by
  decide +kernel
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2986tll c2986tlr (by decide +kernel) c2986tll_closed c2986tlr_closed
theorem c2986trl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986trl.values = true := by
  decide +kernel
theorem c2986trr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986trr.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2986trl c2986trr (by decide +kernel) c2986trl_closed c2986trr_closed
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 11277357217
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d2b0000302000a0001438c630000302b18c0000c0a56300003020000000ca040003123281000000006000004589180000a00262a00000131615
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15498b289c0550000483000098b120ece50000a27959c002551ace90000b52959c00524a8002c59492a2cac04c5cc8059262cb52
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744002830) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 10 3 5 0x1d2b1656b3a402ca5674ac6b18c63180028000), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744002830) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 11277517217
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c383cd3008f023fc00f100c00f033c03f1
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33f3b0330ccf3f3
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 11277997217
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0f34c023c080f10fc4cf000c00f03fc000d
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333f38033c0cf0f3
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 11278157217
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e3008f0200380f10fc4cf000c00f03fc03cd
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333f38033c0cf0f3
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 11278317217
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0008c023c080f10fc4cf000c00f03fc03cd
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f333c3cf0333f380330ccf3f3
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 11278637217
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccd0f343f1ffc00f10337cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f00fc3cf3f30c3c3333f3b0333c38c323cc8c0e333b333
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 11278797217
noncomputable def c2993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf1f0c4f31fcc4ff0ffc0cf000c00f0f3c0c31
noncomputable def c2993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8c32f0c83cd3f37f0dffc7c0df337fcd
noncomputable def c2993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2993tll c2993tlr
noncomputable def c2993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033f338fceff38f0efc38c0effc800ef038cce
noncomputable def c2993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcc3cf0ffc3cc0ff03f3f3cccf0f3c03c30f
noncomputable def c2993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2993trl c2993trr
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2993t⟩
theorem c2993tll_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tll.values = true := by
  decide +kernel
theorem c2993tlr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tlr.values = true := by
  decide +kernel
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2993tll c2993tlr (by decide +kernel) c2993tll_closed c2993tlr_closed
theorem c2993trl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993trl.values = true := by
  decide +kernel
theorem c2993trr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993trr.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2993trl c2993trr (by decide +kernel) c2993trl_closed c2993trr_closed
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 11278957217
noncomputable def c2994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc43cdf3c0ff000c00f033c3ff0
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3cbff20038f3200c8c32f0cbf32
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2994tll c2994tlr
noncomputable def c2994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ff38033c0cfcce3c3bf0e3338fce
noncomputable def c2994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30fc3cf3f3c03f30f
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2994t⟩
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tll.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tlr.values = true := by
  decide +kernel
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994trl.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994trr.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 11279597217
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3230380cd0f34c323fc00f100c00f033c03f1
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333338fcec0cf0f3
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 11279757217
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c8c323cc83f20f340f10fc4cf000c00f03fc0032
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3cf0333338fce0ccf3f3
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 11279917217
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383320f34c323cc8ff003c4cf000c00f00fc03f1
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033c0f3c3cc3333f3b033cccf3f3
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 15116877257
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0003c030f0cc3c33330000c33030cf0c33f30
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd00fc4030d03c340ccccf3c333f0cffc000f1
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2998tll c2998tlr
noncomputable def c2998trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc330c3383cce300cc300e00f34c3cd33f343c0e
noncomputable def c2998trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300fccc3f30cfccf3330ccc333303ccc3f33
noncomputable def c2998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c2998trl c2998trr
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998trl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trl.values = true := by
  decide +kernel
theorem c2998trr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trr.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c2998trl c2998trr (by decide +kernel) c2998trl_closed c2998trr_closed
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 15116877457
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30334330d0fc3400f1cffc00cfc00fc73cf0cc3c00cf00fcc00030cc0c033300c3c333f0
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f030fcc33f0fccc333303cccc03f300cc30ce0f338cfcd00f34c3cd0c0380333
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 15116877477
noncomputable def c3000tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc33cf00cfc330f0000c330300c3c00cf0
noncomputable def c3000tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3403cd30f3403f1cffc00cfc003c4c0cd
noncomputable def c3000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c3000tll c3000tlr
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfcc03f30cfcc3f3303ccccf333fcc0f33300cc33330c338300e0cc383f0e0f3383f33
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3000t⟩
theorem c3000tll_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tll.values = true := by
  decide +kernel
theorem c3000tlr_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tlr.values = true := by
  decide +kernel
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c3000tll c3000tlr (by decide +kernel) c3000tll_closed c3000tlr_closed
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 16397037217
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaab81358b155ca04d593557280039990000c48ca04000013561555de04d62c6e598009aa88aae0000a04000558918000000000602e530000180000a0026aa00000003281
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f150000ba701549ab2e9e2aba6ac79700009ab120caaba6ac7977c540002e9d57880095560154000120c002d58950e000a000143ae59800050ebbe20025558b350000483
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1473844871938) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 12 3 5 0x8aae555ee59aaf1bbe2abbef153e2a0154ab940028000), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1473844871938) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 16397197217
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1316157aa60000a0400000032810000c48ca04c530000281000000006000004589180000a00262a26530000281
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9a70154000120c000262c4839bd4000269c002c58950e298a0000c095328000302000a00014395378009546
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695828401) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf54caa9aa6f9bd402aa65318a654ca53140028000), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695828401) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 16397357217
noncomputable def c3003tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x153280003020000c48ca0400001316152aa604c5ec5ea98000281000000006000004589180000a00262a00000003281
noncomputable def c3003tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9a70154000120c000262c4839bd4000269c002c58950e298c0000c08c630000302000a00014395378009546
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2633620259586) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf54caa9aa6f9bd402a8c6314c6994ca9940028000), c3003t⟩
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  decide +kernel
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2633620259586) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 16397517217
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eab81317b12aaa04cdec400001336152aaa04c5855eaa81316152aae04c5ec5eaa80002810000000ca055528009898000000006000004d89180000a00266a00003123281
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af5262cbd7bbd498b2f5c055266caa7abd40002a9eef50000aa7015498b2f5ea5300004830154000120d5778009546000a0001438002cd8950e555e0025538000266c483
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465254937346) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9981314cd936240048000), (unpackWindows 12 3 5 0x7aae555deaa955555deaabeef555ea0154aa940028000), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465254937346) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 16397997217
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaab801063d7aae0041ec4aaa81337b17aae0019ec400001336152aae0019ec4aab80107b12aaa001985400000032810000c48ca0400280099a8000000006000004d891807aaa0000a05eaa8006615
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540832f7eaf5020cbdf01540332f5eaf50000aa7015499b2a9eaf500ccbd70154000120d5778000842555e0025538002cd8950e554a0000c08002800050e55de0002068000266c483
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107621049917) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cc008266c9b1200240030000), (unpackWindows 9 3 5 0x3d572aaef554aaaaaafabd402a80028000), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107621049917) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 16398317217
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x157280003027be60000c0957780009997bde0002666ef780009992aae04d62c400000032810000c48ca040028009aa80000000060000055891808aae0000a040000135615
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbde0019f3d57780067cfbc540002e9c05526acba77bde0019f3c00026ac4832aae0019e5d5788009556000a0001438002d58950e0154000120e2ab8006797
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228070576898) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 10 3 5 0x22ab955755e2abbeef7bdefbc5402a80028000), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228070576898) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 16398637217
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1572800038255de04d591557780038c92aae04d62c4000013561555ca000e47557c81358b10000000ca06ef88009aa88aae0000a04000558918000000000602e538000180000a0026aa00003123281
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aae9ab32fe2aba6accbfcc540002e9e2ab8072797bc540002e9c05526acba700009ab120c05500004837c54000120d5788009556bbe20001438002d58950ebe620025558aab8072797
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6acab1200240018000), (unpackWindows 13 3 5 0x2af98aae555ef98aaf1bbe2abbf3155e2a0154ab940028000), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 16398797217
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1316157aa60000a0400000032810000c48ca04e538000281000000006000004589180000a00262a26538000281
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9a70154000120c000262c4839bd4000269c002c58950e29ca0000e095328000382000a00014395378009546
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695828401) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf54caa9aa6f9bd402aa6539ca754ca53940028000), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695828401) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
