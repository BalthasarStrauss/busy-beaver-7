(* SBC7_16397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_1LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0RG---_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0LG---_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0RF_0RA0LA_0LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0LF_0LA0RA_0RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LB_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RB_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1RC1LB_0RA0LA_0LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1LC1RB_0LA0RA_0RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16397_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1RC1LB_0RA0LA_0LG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1LC1RB_0LA0RA_0RG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
