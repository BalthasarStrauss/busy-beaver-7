(* SBC7_13519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_1RE1LF_0LE0RA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_1LE1RF_0RE0LA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE0RD_1LG1LA_1RD1LF_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE0LD_1RG1RA_1LD1RF_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13519_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13519_07 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RA1LF_0LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LA1RF_0RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13519_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RD1LF_0LA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LD1RF_0RA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RD1LF_0LA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LD1RF_0RA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1LG_0RD1LF_1RD---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1RG_0LD1RF_1LD---_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_11 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1RG_0RA1LF_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1LG_0LA1RF_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_12 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB1RG_0RD1LF_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB1LG_0LD1RF_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13519_13 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_0RG1LE_0RA1LF_0LD1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_0LG1RE_0LA1RF_0RD1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13519_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LE0RB_0RG1LF_0LA---_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RE0LB_0LG1RF_0RA---_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
