(* SBC7_17050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_00 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_01 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_02 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_03 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_04 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_05 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_06 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_07 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_08 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_1LG0LE_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_1RG0RE_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_09 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_1LG0LE_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_1RG0RE_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_10 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0RA_0LE0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0LA_0RE0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0RA_0LE0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0LA_0RE0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_12 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0RA_0LE0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0LA_0RE0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17050_13 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_1LA0RA_---1LC_0LD0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_1RA0LA_---1RC_0RD0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17050_14 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RA_0LA0LF_0LD---_1LG0LB_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
