(* SBC7_14468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_00 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_01 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG1LE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG1RE_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_02 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RB1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LB1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_03 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RB1LF_0LG1LE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LB1RF_0RG1RE_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_04 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_05 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RG1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_06 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE1LC_1LB1LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE1RC_1RB1RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14468_07 : ~halts (TM_from_str "1RB0RA_0RC0LA_1RD1LE_1LB0RA_0LF---_0LG1LC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1LD1RE_1RB0LA_0RF---_0RG1RC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14468_08 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LA_1RA0LF_1RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14468_09 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LA_1RA0LF_1RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14468_10 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LA_1RA0LF_1RG0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14468_11 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1RD_1RA0LF_1RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_12 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE0LG_1RF---_1LB0LA_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_13 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RE_1RE1LG_1RF---_1LB0LA_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14468_14 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RG_1RE0LE_1RF0LG_1LB0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
