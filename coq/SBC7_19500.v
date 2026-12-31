(* SBC7_19500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LF_1RG1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RF_1LG1RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19500_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1RE_---1RG_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1LE_---1LG_1RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1RE_1LG0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1LE_1RG0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1RE_1LG1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1LE_1RG1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LF_1RB1LA_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RF_1LB1RA_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LF_1RB1LE_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RF_1LB1RE_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB0LF_0RB---_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB0RF_0LB---_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19500_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB0LF_0RB0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB0RF_0LB0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB0LF_0RG---_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB0RF_0LG---_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB1LF_0RF1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB1RF_0LF1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB1LF_0RF1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB1RF_0LF1RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB1LF_1RB---_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB1RF_1LB---_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB1LF_1RE1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB1RF_1LE1LB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RB1LF_1RF0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LB1RF_1LF0LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19500_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RF1LA_1LA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LF1RA_1RA0LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
