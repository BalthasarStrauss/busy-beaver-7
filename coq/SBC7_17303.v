(* SBC7_17303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17303_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RD_1RD1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17303_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RE_1LC1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17303_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RF_1RF1RA_1LC---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LE1LA_0RB0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_1RE1RA_0LB0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE1LB_0RD0LF_0LC1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE1RB_0LD0RF_0RC1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE1LB_1LC0LF_0LC1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE1RB_1RC0RF_0RC1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_06 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LA_0RA1LE_0LF0LA_1RB0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD1RA_0LA1RE_0RF0RA_1LB0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17303_07 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_08 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LA_0RA1LF_0LA---_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RA_0LA1RF_0RA---_0RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LA_0RA1LF_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RA_0LA1RF_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RG_0LA1RF_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_11 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LG_0RA1LF_1RC---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RG_0LA1RF_1LC---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0RE_0RA1LF_0LA---_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0LE_0LA1RF_0RA---_0RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_13 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0RE_0RA1LF_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0LE_0LA1RF_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17303_14 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA1RG_0LA1RF_0RG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
