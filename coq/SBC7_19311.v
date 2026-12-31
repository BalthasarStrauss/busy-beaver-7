(* SBC7_19311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LF_0LB1RC_1LE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RF_0RB1LC_1RE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LF_0LB1RF_---1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RF_0RB1LF_---1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LF_0LC0LD_0RF0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RF_0RC0RD_0LF0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LB0RF_0LD1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RB0LF_0RD1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LA0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RA0LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LA1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RA1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LB0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RB0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19311_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LD_1LB0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RD_1RB0LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LG_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RG_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LG_0RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RG_0LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LG_1LC---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RG_1RC---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF1RC_0LC---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF1LC_0RC---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF1RC_0RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF1LC_0LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19311_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LF0LG_0RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RF0RG_0LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
