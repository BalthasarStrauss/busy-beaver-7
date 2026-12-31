(* SBC7_16209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16209_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1LC_1LA0LB_0LD0RG_---1RE_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1RC_1RA0RB_0RD0LG_---1LE_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16209_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1LC_1LA0LB_0LD0RG_---1RE_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1RC_1RA0RB_0RD0LG_---1LE_1LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16209_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RA_0LA0LA_1RF1RD_---0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16209_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RA_0LA0LE_0LA1RD_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16209_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RA_0LA0LE_0RF1RD_---0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16209_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RA_0LA1LD_0RD1RF_---0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LB_0LG0RC_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RB_0RG0LC_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LB_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RB_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16209_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LB_0LG0RC_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RB_0RG0LC_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LG_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RG_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16209_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LG_0RF1RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RG_0LF1LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16209_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LG_0RG0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RG_0LG0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0LG_1RA0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0RG_1LA0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0RA_0LG0RC_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0LA_0RG0LC_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16209_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA---_0LB0RA_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA---_0RB0LA_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
