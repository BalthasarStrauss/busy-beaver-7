(* SBC7_10423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_10423_00 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE0RF_1LF1RB_0LG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_10423_01 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE1LA_1LF1RB_0LG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_10423_02 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LG_0RE0LD_1LF1RB_0LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;0;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10423_03 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LA0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RA0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_10423_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_---1LB_0RF0LB_1LE1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_10423_05 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_---1LB_0RF0LB_1RG0LE_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10423_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_0RA0LB_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_10423_07 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_0RA0LE_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10423_08 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_0RC0LB_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_10423_09 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_0RC0LE_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10423_10 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_1RA0LB_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10423_11 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_1RA0LE_1LB0LE_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10423_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1RF_0LA---_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10423_13 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10423_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
