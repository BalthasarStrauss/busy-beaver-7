(* SBC7_15283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE0LF_1LF0LD_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE0RF_1RF0RD_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15283_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_1LE0LF_0RA1LC_1RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_1RE0RF_0LA1RC_1LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15283_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_1LE0LF_1RB1LC_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_1RE0RF_1LB1RC_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_0LB0LF_1LE1LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_0RB0RF_1RE1RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_0LB0LF_1LE1LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_0RB0RF_1RE1RG_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_0LB0LF_1LE1LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_0RB0RF_1RE1RG_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_0LC0LG_0RA0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_0RC0RG_0LA0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_0LC0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_0RC0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15283_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE---_1LB0LF_1LE1LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE---_1RB0RF_1RE1RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15283_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LF_0LB0LD_---1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RF_0RB0RD_---1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LG_0LB0LD_---0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RG_0RB0RD_---0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LG_0LB0LD_---1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RG_0RB0RD_---1LE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LG_0LB0LD_0LB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RG_0RB0RD_0RB1LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LG_0LB0LD_0LD0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RG_0RB0RD_0RD0LA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15283_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1LE0LG_0LB0LD_0LD1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1RE0RG_0RB0RD_0RD1LE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
