(* SBC7_15285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0LB1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0RB1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0RA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0LA0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0RA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0LA0LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15285_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1RB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1LB0LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_0LF0LD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_0RF0RD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE1LG_1LF0LD_0LB0RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE1RG_1RF0RD_0RB0LB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---0RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---0LA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1RE_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1LE_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1RE_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1LE_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15285_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RG1LD_1LE---_0RA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LG1RD_1RE---_0LA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
