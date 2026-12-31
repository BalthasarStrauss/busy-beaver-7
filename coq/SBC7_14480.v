(* SBC7_14480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_00 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LG0LF_---1LD_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RG0RF_---1RD_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14480_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE1LA_1RC1LF_0RC1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE1RA_1LC1RF_0LC1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_02 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_0RB1LF_0LA0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_0LB1RF_0RA0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_03 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_1LB1LF_0LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_1RB1RF_0RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_04 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_1LF1LF_0LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_1RF1RF_0RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_05 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_1RG1LF_0LA0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_1LG1RF_0RA0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_06 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_1LG1LF_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_1RG1RF_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_07 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_1LG1LF_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_1RG1RF_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_08 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LG_1LB1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RG_1RB1RF_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_09 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LG_1LF1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RG_1RF1RF_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_0RA1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_0LA1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_0RB1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_0LB1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_0RG1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_0LG1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_1LB1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_1RB1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14480_14 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_1LG1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_1RG1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
