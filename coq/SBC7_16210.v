(* SBC7_16210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16210_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0RA_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0LA_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16210_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0RB_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0LB_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16210_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0RB_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0LB_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_16210_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB1LD_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB1RD_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B G [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16210_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB1LD_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB1RD_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB1LG_0RG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB1RG_0LG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB1LG_0RG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB1RG_0LG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB1LG_0RG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB1RG_0LG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16210_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LF0LG_0RC1RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RF0RG_0LC1LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16210_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LF0LG_0RC1RA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RF0RG_0LC1LA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0RB1LB_0LG0LE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0LB1RB_0RG0RE_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16210_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0RB1LG_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0LB1RG_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB0LG_0RD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB0RG_0LD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LA_0RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RA_0LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16210_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
