(* SBC7_14454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14454_00 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0LG_1LF1LB_0LC1RE_1RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0RG_1RF1RB_0RC1LE_1LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14454_01 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RG_1LF1LE_---0LD_0LA0LA_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0LG_1RF1RE_---0RD_0RA0RA_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_02 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LB_0LA0RF_---1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RB_0RA0LF_---1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14454_03 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_04 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LE0LB_0LA---_0LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RE0RB_0RA---_0RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_05 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LE0LB_0LA---_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RE0RB_0RA---_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_06 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LE0LB_0LA---_0LA0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RE0RB_0RA---_0RA0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0LA---_0LA0RF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0RA---_0RA0LF_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14454_08 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0LA---_0LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0RA---_0RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0LA---_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0RA---_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0LA---_0LA0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0RA---_0RA0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_11 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0LA---_0LA0RF_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0RA---_0RA0LF_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0RC---_0LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0LC---_0RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14454_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0RC---_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0LC---_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14454_14 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LF_0LF0LB_0RC---_0LA0RF_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RF_0RF0RB_0LC---_0RA0LF_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
