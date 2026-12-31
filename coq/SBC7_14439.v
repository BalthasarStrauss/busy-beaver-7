(* SBC7_14439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14439_00 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LD_0LA0RE_0RF1RD_1LF1LD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RD_0RA0LE_0LF1LD_1RF1RD_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14439_01 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LE_0LG0RE_1RF0LD_0RC0RA_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RE_0RG0LE_1LF0RD_0LC0LA_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14439_02 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14439_03 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14439_04 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1RC0LE_1LD1RE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_14439_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE1RA_0LF0RE_0LA1LD_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14439_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RB_0RE0RA_1LF1LF_1RF0LA_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14439_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LC0RD_1RC1RE_1LF0RA_0LA0LF_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14439_08 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LE_0LE0LC_0LA0RF_0LA0RE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RE_0RE0RC_0RA0LF_0RA0LE_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14439_09 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LE_0LE0LC_0LA0RF_0RD0RE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RE_0RE0RC_0RA0LF_0LD0LE_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14439_10 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_0LB0LE_1LF1LF_0LA0RF_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_0RB0RE_1RF1RF_0RA0LF_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14439_11 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_0LB0LE_1LF1LF_0LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_0RB0RE_1RF1RF_0RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14439_12 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_0LB0LE_1LF1LF_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_0RB0RE_1RF1RF_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14439_13 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_0LB0LE_1LF1LF_0LA0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_0RB0RE_1RF1RF_0RA0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14439_14 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_0LB0LE_1RG1LF_0LA0RF_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_0RB0RE_1LG1RF_0RA0LF_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
