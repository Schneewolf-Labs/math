import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c131M : Machine 4 := unpackMachine4 7795843497
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3496000f48400000032010001a7e68664de0e318e89378000e3a24de00718e8937918c63a00690f4f5e4000c3d3f320003474fcc801a43d59ab0000000018092d00000600069000058c01a51d59ab0069474f5e4
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x349b18eb96cd26807ae5b349a38eb96cd25c63ab3f349601eacfcd258e3ab3f000da7e654cd25800040301a438e9ed8069463a7b60000fcd0c08d268e31d71349b18c75c4000006430201a401e9eb80030003913
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 903688428913) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e871d007ad3f318c471880718e9e3d3c0018000), (unpackWindows 5 3 5 0xd2349a692c0030000), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 903688428913) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 10355843497
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59b58193396000ec840000003201019d69357500670ecd5d4000126d60640035a4dab8000c3b36ae0067000058c00000000601cb40000180000d2936ae00674a4d5d4
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x349b5743000d66d5d0cce58ed29373397294a4dcce5da52937339601da4dc06700766ae3396000100c0675a526ae0000dac0c080674a526ae019c3b49ab80030003713
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1dacdac9b51da5694a5290ecdb49b29340018000), (unpackWindows 4 3 5 0x19c672c0030000), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 11635843497
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x649170d2db122e20000d17000019170d6d20001645c35b4800648370d2db0019e45c6213800018370d6d20019200000b0c0000000000c0122c80000030000678371884e000160dc35b48
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1922c00d17225648b00345c895922c00037084000070d6d45900019c62171e400000000c40100001c35b506405920dc60b8448b88345145c122e2451451700164917182e10648b0000dc21
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319829038092656) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x649145c34b8059245170d2e0164800dc34b801920d170d2e01648345c34b8000035b5060200001885c5869648b45145c895922c34517224648b45145c890000000c41808019200370d2e
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5922d145c898c00167188527300019c35b494d648b003722635922c345c898c648b0d1718371922d145c60dc019245c60e2f000180003484c01920dc60e2f1922c00dc60dc000671839e4b
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110548163233795) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110548382669961) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x71885145c0d17000dc70d6d17180dc6114510d14400d145c34370d0000c0000), (unpackWindows 7 3 6 0x160164801925922c648b000180000), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319829038092656) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110548163233795) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110548382669961) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 15475843497
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd258003d21936e000e1040690f4f5e40000000c80400069f9a1901a43875ab00690e1d6b4000000006024b4000018001a400016300030f4fcc8
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x349a01c2fdc0030003913349601eaefc00369f9953349601c3b78d268070ede00000190c080003f3430201a401e9eb8d258000403
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2524232824937) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d69f900e03d3c0018000), (unpackWindows 5 3 5 0xd2349a692c0030000), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2524232824937) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 20595843497
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x61f7919000c3c3ef000680f0f5dc0000000c8040680f156ac000000006020b4000018001a000016300680f1b6b4
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd068078def341601e2afc00361f784b341a01e375cd05800040300000190c080003ef230201a001e1eb80030003813
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894829607969) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x78c3ee3c3c0018000), (unpackWindows 4 3 5 0x1a0682c0030000), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894829607969) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 23155843497
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59b58193396000ec840000003201019d69b57500670ecd5d4000136d60640035a6dab8000c3b36ae0067000058c00000000601cb40000180000d39b6ae00674e6d5d4
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x34db5743000d66d5d0cce58ed39b7339739ce6dcce5da739b7339601da6dc06700766ae3396000100c0675a736ae0000dac0c080674e736ae019c3b4dab80030003713
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1dacdacdb51da769ce7398ecdb4db39b40018000), (unpackWindows 4 3 5 0x19c672c0030000), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24435843497
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd058003c2100000190c080680f0d5dc0000000c80400061b791901b43c57af006d0f1febc000000006020b4000018001a000016300030f0dbc0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6d0f1f7f736ba01e3ffc00361b784b36ba01e3f5c00363efd6b01a03c55ebcd058078ab701a001e1ab8d058000403000c000e04c00362afd43
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57615106) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3c7c03c61b71e2a3c340018000), (unpackWindows 5 3 5 0xda01a0682c0030000), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57615106) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 119043497
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc10f30400c10c30730c1300f0033c000c0c030000f0c33c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30c30c3cc30c0cc30c00f300300c08033e30cf800c3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2682243497
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300c3c0cc200cf830030030430c1000c0c030000f00302
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 7802243497
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x341637bf1c4d058003c21341601bf1c40000003201000c3c5a7a00033f169e800018b4e8660be0def7e082f8000df820be006f7e001a03c59730000000018082d00000600068000058c01a0fc597320be3def7e0
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3416f7e396cd058078e5b341637e396c06d3df8b3701b401e2cdc06d0df8b37000d8b4e14cd058000403000c3c375080033f0dd4201a037e1ab80000064302000169d0c0806800786ae01a0f7e1ab80030003813
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894894537841) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7e06fc00787e2c3c5b169bdef1bde01bc0018000), (unpackWindows 4 3 5 0x1a0682c0030000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894894537841) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 9082243497
noncomputable def c141tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x49d0a417b01275b76dd072dd0a417b01274376dd0049c01db741cb74376dd072dd6ddb7401275a90dd0049d0a43741cb75a90dd072dc0001630000000018072d00000600067000058c72dd0a43741cb70076dd0
noncomputable def c141tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9521bb395b97486ece64e5d21bb399396000ec84ce58003b215b96000ec84ce5d21bb39049d6dd97b012743765ec72dd6dd97b012700765ec049d6a417b1cb700765ec72dd0dd97b00000003201
noncomputable def c141tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973364000236) c141tlll c141tllr
noncomputable def c141tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x93963b52184ce58ed48615b963b5218400952148615b9748521864e5d214861000c3b5218400352148619397bb6ece40096edbb393397bb6ece56e58edbb3993963b6ece40090edbb395b97bb6ece4ce5d214861
noncomputable def c141tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6700766ae72dd6a41ab81275a906ae049d0a41ab806742906ae72dd0a41ab80675a906ae00010a424680096ed486100000190c096e5eed4861000dbb52184ce5eed48619397bb521840005a9091a
noncomputable def c141tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2431469665) c141tlrl c141tlrr
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886255237945) c141tll c141tlr
noncomputable def c141trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x93963b370e8ce58ecdc3a5b963b370e8009520dc3a5b9748370ea4e5d20dc3a000c3b370e8003520dc3a72dd6dd9ab81275b766ae049d0dd9ab812700766ae019d0dd9ab9cb743766ae019d6dd9ab8ce5d20dc3a
noncomputable def c141trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12c4290a3701b10a428ddcbc4290a375b96000100c0005b7694a3396000100c003000371300016a425280096ecdc3a00010a425296e5eecdc3a000dbb370e8ce5eecdc3a9397bb370e8000437694a
noncomputable def c141trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2431441978) c141trll c141trlr
noncomputable def c141trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16e58ed474393974851d0c009521474304b16dda8dc06c5b76a3772f16dda8dd6e5d21474372f10dda8dc12c0076a3701b10dda8dc06c0076a3772f16a428dc12c5a90a3772f001da8dc12c4376a37
noncomputable def c141trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96edb75b5b97bb6dd6e4e5eedb75b93963b6dd6c009521b75b5b963b6dd6c0090edb75b5b97486dd6d6e5800375b9396000dd6e4e5eed474300243b51d0d6e5eed47430025bb51d0e4e5d21b75b
noncomputable def c141trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535522649923) c141trrl c141trrr
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29085993527) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973269522094) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6edb1db7486edbb437600edbb5076a5214b5210a400018000), (unpackWindows 9 3 5 0x12049ce5b806749cb5b96672c0030000), c141t⟩
theorem c141tlll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlll.values = true := by
  decide +kernel
theorem c141tllr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tllr.values = true := by
  decide +kernel
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973364000236) c141tlll c141tllr (by decide +kernel) c141tlll_closed c141tllr_closed
theorem c141tlrl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlrl.values = true := by
  decide +kernel
theorem c141tlrr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlrr.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2431469665) c141tlrl c141tlrr (by decide +kernel) c141tlrl_closed c141tlrr_closed
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886255237945) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trll.values = true := by
  decide +kernel
theorem c141trlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trlr.values = true := by
  decide +kernel
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2431441978) c141trll c141trlr (by decide +kernel) c141trll_closed c141trlr_closed
theorem c141trrl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trrl.values = true := by
  decide +kernel
theorem c141trrr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trrr.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535522649923) c141trrl c141trrr (by decide +kernel) c141trrl_closed c141trrr_closed
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29085993527) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973269522094) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 15482243497
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300cfc0cc200cf830030030430c1000c0c030000f00302
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 20602243497
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3416000f0840030f179e80000000c80400062f3a1901a03c75ab00680f1d6b4000000006020b4000018001a000016300680f175cc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd068078ef701b401e2efc00362f3853341601e3b7cd058000403000179d0c0806800787ae000c3c3f5080030003813
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2f8bcc0018000), (unpackWindows 4 3 5 0x1a0682c0030000), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 21882243497
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc080cc20f30730c1033073cc100304033c30cf0003c000c0c030300f030c1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cc3cc30c0cc3cf30f30030030cc33ecf308033e0c00c30c3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 125443497
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0800c10c30730c1300f0033c000c0c030000f0c33c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30c00c330cf83003cc00c30c3
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 2624643577
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2000c0c3030400200c003c0004302
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 3904643577
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0308003030c00200c003c0304302
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 14144651577
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c2030c0c100c0c3000f00cd
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 14144659577
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0c20008302000c0c1003403c00c0c3000040cd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 14144675577
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c2030c0c100c0c3000f00cd
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 14144691577
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf000c10ffc0003c00cf030f00f3c00330000c0303003cc033f0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00c30330c003f00c0800c20033403cd03f340cc2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 14144707577
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c2030c0c100c0c3000f00cd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 14144755577
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030c302030803f33f40c103f7c3000c0c3000f3cfd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 15427843577
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e030c0c100c003c3004302
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 15431043577
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f030800e000c0c1000800100c003c3004302
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 15434243577
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20038003030400200c003c3004302
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 15437443577
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e000c0c3030430200c003c30040c2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 15443843577
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e030c0c100c003c3004302
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 15447043577
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f030800e000c0c1000800100c003c3004302
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 15450243577
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20038003030400200c003c3004302
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15453443577
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e000c0c3030430200c003c30040c2
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 15463043577
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 15466243577
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08c020c080c100c003c30070c1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f03e030b0c200fb003
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 15469443577
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c23304302cc08c01030403c00c3030c0f30c1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc0c3c30ccc30cfb33e330803ec0f8c03
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15479043577
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 15482243577
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15485443577
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 16704643577
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fc00c0c2c3080c3cc08c020c080c100c003cc304f02
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 18003843577
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x369a37bf164da68003c21369a01bf1640000003201000c3c727a00033f1c9e800018e4e8674db0def7e0d36c000df834db006f7e001a03c717300000000180d3500000600068000058c01a0fc717334db3def7e0
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x369af7e2dccda68078b73369a37e2dcc06d3f1c6af01b40001abc06d0f1c6af000d8e4e14cda68000403000c002f508003638bd4201b437e38d800000643020001c9d0c0806d0078e3601b4f7e38d80030003813
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 938112646233) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfc7078e3df81bf001e31c9bdef1bde01bc0018000), (unpackWindows 4 3 5 0x1b46d340030000), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 938112646233) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 18007043577
noncomputable def c170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x49d0d42ba01275ab65d4c35d0d42ba012742b65d4049c01d97530d742b65d4c35d6ad97501275b505d4049d0d417530d75b505d4c35c00016300000000180c3500000600067000058cc35d0d417530d700765d4
noncomputable def c170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96a15b396e1ba856ce6586ea15b39961a000ec84d868003b216e1a000ec84d86ea15b39049d6adaba012742b6ae8c35d6adaba01270076ae8049d6d42ba30d70076ae8c35d0adaba00000003201
noncomputable def c170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3356344257256) c170tlll c170tllr
noncomputable def c170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b868eda861000c3b6a184d868eda861961ba86a184d86ea1a8616e1ba86a1840096a1a86100255b56ce5b86d6d5b39961b5b56ce40090ed5b396e1a3b56ce65868ed5b39361b5b56ce40036a1a861
noncomputable def c170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12c5b50d3601b16d434db0dc5b50d36c3710d434d80005b5091a01b10d434d812c4350d3600000190c0a586d6da86100255b6a184d86d6da86100243b6a18400356da8616e1b5b6a184000435091a
noncomputable def c170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2578740783201) c170tlrl c170tlrr
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 929473321785) c170tll c170tlr
noncomputable def c170trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2586ea0bc3a361ba82f0e9b86ea0bc3a6e1a002f0e8003000bc3a361a002f0ea586800bc3ac3716adb4d812c42b6d3601b16adb4d806c42b6d36c37001db4d812c0076d36c3710adb4d812c5ab6d36
noncomputable def c170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30003713361a000100db86800040300010ada528000435094a00016d425280005ab694a961b5b2f0e8d86d6cbc3a6e1b5b2f0ea5868ecbc3a361a3b2f0e9b868ecbc3a00243b2f0e800956cbc3a
noncomputable def c170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527116346) c170trll c170trlr
noncomputable def c170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b868eda743961ba869d0c0096a1a74304b16ad9abc12c42b66afc3716ad9abdb86ea1a74304b001d9abc12c5b506afc37001d9abc12c43506afc3700001abf0dc43506afc3716d41abf0dc42b66af
noncomputable def c170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x956d575b6e1b5b55d6e586d6d575b961a3b55d6c0096a1575b6e1a3b55d6c0090ed575b6e1ba855d6db86800375b961a000dd6e586d6da74300243b69d0db86d6da74300255b69d0e586ea1575b
noncomputable def c170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2578740782915) c170trrl c170trrr
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28991030959) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28991515958) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56da1db5a86ad5b42b600ed5b5476aea15b6a10d400018000), (unpackWindows 9 3 5 0x258c37003600094b0d6e1a6c340030000), c170t⟩
theorem c170tlll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlll.values = true := by
  decide +kernel
theorem c170tllr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tllr.values = true := by
  decide +kernel
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3356344257256) c170tlll c170tllr (by decide +kernel) c170tlll_closed c170tllr_closed
theorem c170tlrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrl.values = true := by
  decide +kernel
theorem c170tlrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrr.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2578740783201) c170tlrl c170tlrr (by decide +kernel) c170tlrl_closed c170tlrr_closed
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 929473321785) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trll.values = true := by
  decide +kernel
theorem c170trlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trlr.values = true := by
  decide +kernel
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527116346) c170trll c170trlr (by decide +kernel) c170trll_closed c170trlr_closed
theorem c170trrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrl.values = true := by
  decide +kernel
theorem c170trrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrr.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2578740782915) c170trrl c170trrr (by decide +kernel) c170trrl_closed c170trrr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28991030959) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28991515958) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 18039043577
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30800c20c30b3cc1033043cc100c0830c130cf000c1300f00030300c0003c00cf330c1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc03f00cff3cc30330c3cc3000fc30c3cc00c00c330cf83cc2cf308033e0c00f30c3
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 128651217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x302030c030030400d
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 128667217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c302000c00d00c00010304002
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 128675217
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c302000c00d00c00010304002
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 157531237
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc04001cf30fccc0070cc3330f0c0c3330c03303cc
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c02cff70fd0ff40020cf4fc100f43c1c304cc1cf040fd
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c30c0f303c30c003c00c30ecc08f02cc38c03
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 189531237
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d0cf733dcf04fc1c304cc10f0403d
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0c0c3c30ccc33c0833ecff4302cc0b33e
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 128731277
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c100f400100c0c3030300c1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030f302000b0020c08f02
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 128731297
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30403d03f400100c0c3030300c1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cf02c008302cc08003
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 138331377
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3000830200380c100f4c0c00c0c3000040fd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 170331377
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd00040c100c0c3030330c1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c003c00c0c33c0803e3008302cc0b03e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 3968731397
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f0008302000c0c100f4c0c00c0c3000040fd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 16768731397
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd00040c100c0c3030330c1
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0c3c30c03f3c080033008302cc0b003
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 138331457
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f400100c0c3030f3c01
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33038003030f302000b0020c08f02
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 170331457
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd000b0c100f40fd0007c0100c0c3030f00c1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30fc3e000f0033c0bf02f008302cc08c3e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 128731477
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd00040c100c0c3030f30c1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000f003030cf02f008302cc0bf02
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 128731497
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd000b0c100f40fd000700100c0c3030f00c1
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c003c00fc03cc08f02300bc020c0bf02
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 138331577
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e000830203380c100f4c3c00c0c3000040fd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 170331577
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00803d03f70fd00040c100c0c3030f30c1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0fe000f003fc08c3e0c0b3023c080fe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 138339217
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c3020038003030403d00c00013004002
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 147939217
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800e0304030300403d
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 157539217
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c3020038003030403d00c00013004002
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 170339217
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f4002c0080c100c000130070c1
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f03ecc08f0200f8003
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 179939397
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400c100f043001000c000f000330f001
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c03030030c003e003f4030203c08303e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 179939597
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c303e0030c0f02003f40302000f8003d0030403c10c0040030003c000fc3c004303d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1466339217
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e030c03d00c0c010304302
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 189539217
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e0304030300403d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 128747217
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc08003c00803d00080c100c0001c304c02
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 128755217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00803d00080c100c0001c0070c1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c0030c0b3023c0b003
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1408787217
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03080c300f40300304302
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 3968787217
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2000c0c300f400200c00010304302
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 14208787257
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300830200080fdc3f7002c3070010304c0c00c0c30000403d
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff0c3c00c0c300ff3c23f0b0c23c080c20f08003
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14208787277
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203f70fd00080c1c304c0c00c0c30000403d
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff030f0c300ff3c23f0b0c23c080c20f08003
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14208787297
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc0800203f70fdc0080c1c304c0c00c0c30000403d
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff030f0c300fcfc2000c3c2030b0c2cf0b003
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 14208787477
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b302c00b0fd000bc0200f40c1c304c3c00c0c3000040fd
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc30f003030c03fff0b3c23f0b0c2fc080c20f08003
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 14208787497
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0bc020c0b002c3f4002300803d03070c1000403030c0c3cc0040fd
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00fc0ff030f003f00f0c3ff0b3c23f0b0c2fc080c20f08003
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 15491987217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e030c03d00c0c010304302
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 16768787217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b002300b0c100c0001030403d
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c0033c080c2c30b003
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 195843217
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xe030c0300304302
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 199043217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c00e000c00200c00010304302
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 202243217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3003800300080300304302
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 205443217
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3003800300080300304302
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 211843217
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xe030c0300304302
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 215043217
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c00e000c00200c00010304302
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 218243217
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3003800300080300304302
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 221443217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3003800300080300304302
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 227851237
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000300cd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 227851257
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0803e00040c100c0c3000300cd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 227851277
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f800303040cd00c0c300030002
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 227851297
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f800303040cd00c0c300030002
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 227851337
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000300cd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 227851357
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0803e00040c100c0c3000300cd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 227851377
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f800303040cd00c0c300030002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 227851397
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f800303040cd00c0c300030002
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 227851437
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 227851457
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3033430200f8c0100c0c3000f00c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 227851477
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c03e0c0b3023c08003
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 227851497
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c03e0c0b3023c08003
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 227851537
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f00fc33f03f000c0c3003c003c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c30203043c1033403e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 227851557
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 227851597
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 227859217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0803e030400d00c0c3000040cd
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 227867217
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e030403030c00cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1507875217
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030c0cd00c0c300304302
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2787875217
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c30200f800303040cd00c0c300004002
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 4067875217
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3033400200c0c300304302
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 5347875217
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3033400200c0c300304302
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 7907875217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030c0cd00c0c300304302
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 9187875217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c30200f800303040cd00c0c300004002
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 10467875217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3033400200c0c300304302
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 11747875217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3033400200c0c300304302
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 14307875217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0cd00c0c300304302
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 15587875217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0803e030c0c100c0c3030040cd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 16867875217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cd000b0c100c0c3003040cd
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c003cc08f0200fb003
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 18147875217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c0c3003040cd
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c003cc08f0200f8c03
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 21987875217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0cd00c0c300304302
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 23267875217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 24547875217
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0cd00c0c300304302
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 227891217
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10f3c033f00ffc00f30000c0303000cc030f0
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300cf80f3e0030c03020033403cd03f34003e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1507899217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 2787899217
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0c00c3000f803020030800030000800c1003340001000c0303000c040c02
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 4067899217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c000f0000c00c2000f803030300800cd000080301000c03030003040302
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5347899217
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c000f0000c00c2000f803030300800cd000080301000c03030003040302
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 7907899217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 9187899217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0c00c3000f803020030800030000800c1003340001000c0303000c040c02
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10467899217
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c000f0000c00c2000f803030300800cd000080301000c03030003040302
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 11747899217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c000f0000c00c2000f803030300800cd000080301000c03030003040302
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14307899217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 15587899217
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3000fc003e00c0800c200c0c00c1003343001000c0303000c040c02
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 16867899217
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc020300b0c02c000b00cd000083002c0304c301003040301000c03030c0c0400cd
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030c003f30c0c0303c0c0c00c30000f00c2000f8c30200c0b030200308c003
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 18147899217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c02c3008cc023000b00cd000080c02c0304c301003040301000c03030c0c0400cd
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030c003f30c0c0303c0c0c00c3c000c003e0000c00c2c0c08c302c03083003
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 21987899217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 23267899217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 24547899217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00cd030080301000c03030003040302
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 227907217
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e030403030c00cd
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1507915217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033430200c0c3003040c2
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2787915217
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3003c003030803e0c0c0cd000800100c0c300304302
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 4067915217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f00f80030c0c0020c080c100c0c3003340c2
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 5347915217
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f00f80030c0c0020c080c100c0c3003340c2
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 7907915217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033430200c0c3003040c2
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
