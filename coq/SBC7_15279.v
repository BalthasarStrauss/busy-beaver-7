(* SBC7_15279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_0LC0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_0RC0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_0LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_0RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_0LC0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_0RC0LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_0LC0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_0RC0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_0LC1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_0RC1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LB0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RB0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0LE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC0LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LC1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RC1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1RE1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1LE1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15279_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0RF0LD_0LB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0LF0RD_0RB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
