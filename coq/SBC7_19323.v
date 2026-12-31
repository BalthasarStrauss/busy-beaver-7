(* SBC7_19323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19323_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---0LG_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---0RG_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19323_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19323_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---1RG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---1LG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---1RG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---1LG_1RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_0LE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_0RE0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_0LG0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_0RG0LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_0LG1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_0RG1LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_1LG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_1RG0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_1LG1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_1RG1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_1RG0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_1LG0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0LB0LF_1LE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0RB0RF_1RE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19323_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LF_0RF0LD_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RF_0LF0RD_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19323_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE0LG_0LF0LD_1LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE0RG_0RF0RD_1RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
