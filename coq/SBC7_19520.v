(* SBC7_19520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE---_0LB0LF_1LE1LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE---_0RB0RF_1RE1RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_---1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_---1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_0LD1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_0RD1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19520_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_1RB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_1LB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE1LG_0LB0LD_---1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE1RG_0RB0RD_---1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_06 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_0RE---_1LF0RG_1LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_0LE---_1RF0LG_1RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_0RE---_1LF1LG_1LG0LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_0LE---_1RF1RG_1RG0RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_0RE0RG_1LF---_1LG1LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_0LE0LG_1RF---_1RG1RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1RE---_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1LE---_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0RD_1LE1LD_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0LD_1RE1RD_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0RD_1LE1LD_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0LD_1RE1RD_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0RD_1LG1LE_1LF0RG_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0LD_1RG1RE_1RF0LG_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19520_14 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_0RD1LE_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_0LD1RE_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
