(* SBC7_15631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1RG0LG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1LG0RG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0LF_1RG0RG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0RF_1LG0LG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_06 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0LB0RF_0LG1LF_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0RB0LF_0RG1RF_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_0RA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_0LA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE---_1RB0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE---_1LB0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LF_0LB1RC_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RF_0RB1LC_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LF_0LB1RC_1LE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RF_0RB1LC_1RE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15631_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LF_0LB1RF_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RF_0RB1LF_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15631_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LF_0LB1RF_---1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RF_0RB1LF_---1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15631_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LF_0RF1RF_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RF_0LF1LF_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15631_14 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB1LD_1LE0LG_0LB0RF_0LD1LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB1RD_1RE0RG_0RB0LF_0RD1RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
