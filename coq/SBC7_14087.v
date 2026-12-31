(* SBC7_14087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB1RF_0RG0LA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB1LF_0LG0RA_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14087_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB1RF_0RG0LA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB1LF_0LG0RA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_02 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB1RF_0RG0LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB1LF_0LG0RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0LF_0LB1LF_0RG---_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0RF_0RB1RF_0LG---_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0LF_0LB1RC_0RG---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0RF_0RB1LC_0LG---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_05 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB0LF_0RG---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LG---_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RF0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LF0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LG---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_08 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RG---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LG---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_09 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_10 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE1LF_0LB0LF_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE1RF_0RB0RF_0LG---_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE1LF_0LB0LG_0RF0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE1RF_0RB0RG_0LF0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE1LF_0LB0LG_0RG---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE1RF_0RB0RG_0LG---_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE1LF_0LB1RC_0RG---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE1RF_0RB1LC_0LG---_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14087_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0LF_0LB1RG_0RB0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0RF_0RB1LG_0LB0LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
