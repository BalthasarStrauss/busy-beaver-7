(* SBC7_7674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LD1LF_0LA---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RD1RF_0RA---_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LD1LF_0LA---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RD1RF_0RA---_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LD1LF_0LA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RD1RF_0RA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_03 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LD1LF_0LA1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RD1RF_0RA1RB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_04 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF---_0LA---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF---_0RA---_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7674_05 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF---_0LA---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF---_0RA---_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_06 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF---_0LA1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF---_0RA1RB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7674_07 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0LA_0LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0RA_0RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_08 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0LG_0LA---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0RG_0RA---_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_09 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RB_0LA---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LB_0RA---_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_10 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RC_0LA---_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LC_0RA---_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_11 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RC_0LA---_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LC_0RA---_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7674_12 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RC_0LA---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LC_0RA---_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7674_13 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RF_0LA---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LF_0RA---_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7674_14 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_0RE0LF_1LF0RF_0LA1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LF_0RA1RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
