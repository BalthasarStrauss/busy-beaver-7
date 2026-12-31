(* SBC7_15303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE---_0LB0LG_0RB1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE---_0RB0RG_0LB1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE---_0LB0LG_1RB1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE---_0RB0RG_1LB1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_0RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_0LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15303_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---0RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---0LA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RB_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RB_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LB_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RB_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1RE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1LE_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15303_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1RE_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1LE_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15303_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1LD_1LE---_0RA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG1RD_1RE---_0LA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
