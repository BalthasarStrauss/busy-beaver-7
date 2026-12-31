(* SBC7_14264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14264_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA0RA_0LD1RE_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA0LA_0RD1LE_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14264_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RA0LD_1LA---_0LF1LA_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LA0RD_1RA---_0RF1RA_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14264_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RA0LD_1LA1LG_0LE0RA_0LC1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LA0RD_1RA1RG_0RE0LA_0RC1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA---_0LF1LA_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA---_0RF1RA_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA---_0LF1LA_0LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA---_0RF1RA_0RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA---_0LF1LA_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA---_0RF1RA_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA---_0LF1LA_0LG0RC_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA---_0RF1RA_0RG0LC_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA---_0LF1LA_0LG0RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA---_0RF1RA_0RG0LF_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF0LG_0LC0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF0RG_0RC0LA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF0LG_0LC0RA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF0RG_0RC0LA_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF0LG_0LC0RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF0RG_0RC0LA_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF0LG_0LC0RG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF0RG_0RC0LG_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF1RA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14264_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF1LA_1RG0RA_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA---_0RF1RA_1LG0LA_0RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
