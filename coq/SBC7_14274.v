(* SBC7_14274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14274_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LE0LE_0LA1RF_0LC1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RE0RE_0RA1LF_0RC1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14274_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LE0RE_0LA1LF_0LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RE0LE_0RA1RF_0RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14274_02 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LG0LE_---1RF_0LC0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RG0RE_---1LF_0RC0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14274_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LG0LE_---1RF_0LC1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RG0RE_---1LF_0RC1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14274_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LG0LE_---1RF_0LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RG0RE_---1LF_0RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14274_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LG0LE_---1RF_0LC1RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RG0RE_---1LF_0RC1LD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14274_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RC_1LF1RE_0LB0RC_1LE1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LC_1RF1LE_0RB0LC_1RE1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14274_07 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RF_0LE1LE_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14274_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RF_1RA0LE_0LD1RC_0RB0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14274_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RF_1RA0LE_0LD1RC_0RC0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14274_10 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RG_1LF0RE_0RC0LE_1RA1RE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14274_11 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14274_12 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14274_13 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LE_1LE0RG_0LA1RF_0RC1LF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14274_14 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RE_0LE1LG_0RG1LF_1RC0LF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
