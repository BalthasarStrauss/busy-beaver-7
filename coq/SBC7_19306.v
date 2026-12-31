(* SBC7_19306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_0RF1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_0LF1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_0RG---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_0LG---_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1LG---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1RG---_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RC1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LC1LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19306_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RE---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LE---_0LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RE0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LE0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1RC_0LB0LD_0RA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1LC_0RB0RD_0LA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE1RC_0LB0LD_1RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE1LC_0RB0RD_1LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1RC1LE_0LB0LG_1RE---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1LC1RE_0RB0RG_1LE---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG0RD_1LF1LE_1LD0RF_0LB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG0LD_1RF1RE_1RD0LF_0RB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG1LD_1LE1LF_0LF0LD_0RB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG1RD_1RE1RF_0RF0RD_0LB0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19306_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG1LD_1LE1LF_0RD0LD_0LB0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG1RD_1RE1RF_0LD0RD_0RB0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
