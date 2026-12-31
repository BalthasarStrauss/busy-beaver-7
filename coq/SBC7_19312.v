(* SBC7_19312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19312_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LF1RC_0RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RF1LC_0LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19312_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LF1RC_0RG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RF1LC_0LG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19312_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LF1RC_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RF1LC_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19312_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LF1RC_1RE---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RF1LC_1LE---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RG_0LB0LF_0RG0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LG_0RB0RF_0LG0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19312_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_1LA1LF_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_1RA1RF_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RA0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LA1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RA1RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LB0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RB0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LB0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RB0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LB0RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RB0LB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1RE0LF_0LF1LF_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1LE0RF_0RF1RF_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE0LF_0LB0LD_0LG1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE0RF_0RB0RD_0RG1RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1LA_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1RA_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19312_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_0LG0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_0RG0LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
