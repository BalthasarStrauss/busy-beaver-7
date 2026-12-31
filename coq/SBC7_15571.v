(* SBC7_15571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LD_0RE0LF_1LF1RB_0LA---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RD_0LE0RF_1RF1LB_0RA---_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LD_0RE0LF_1LF1RB_0LA---_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RD_0LE0RF_1RF1LB_0RA---_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LD_0RE0LF_1LF1RB_0LA1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RD_0LE0RF_1RF1LB_0RA1RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15571_03 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LF_1RE0LG_1LE0LA_1RB---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RF_1LE0RG_1RE0RA_1LB---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15571_04 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LG_0RE0LF_1LF1RB_0LA---_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RG_0LE0RF_1RF1LB_0RA---_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15571_05 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1LG_0RE0LF_1LF1RB_0LA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1RG_0LE0RF_1RF1LB_0RA---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_06 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LD1LF_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RD1RF_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_07 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF---_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF---_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_08 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF---_0LA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF---_0RA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_09 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0LG_0LA---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0RG_0RA---_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_10 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RF_0LA---_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LF_0RA---_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_11 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RG_0LA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LG_0RA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_12 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF1LF_0LA---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF1RF_0RA---_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_13 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF1LG_0LA---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF1RG_0RA---_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15571_14 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF1RG_0LA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF1LG_0RA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
