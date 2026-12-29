(* SBC7_2383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2383_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2383_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_1RG---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_1LG---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2383_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RA_1RG---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LA_1LG---_1RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_2383_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RG_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LG_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2383_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LF1LG_1LA0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RF1RG_1RA0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2383_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LF_1RB0LE_1LC1LF_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_---0LE_1LB0LE_0RG0LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB---_0RG1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB---_0RG1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB---_0RG1LD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LG_0RC0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LG_0RC0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LG_0RC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LG_0RC0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2383_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LG_0RC0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
