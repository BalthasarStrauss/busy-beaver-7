(* SBC7_10304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_00 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10304_01 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_02 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_03 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_04 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_05 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RG_0LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LG_0RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10304_06 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF1RA_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF1LA_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_07 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RE_1LB0LB_0RF0LA_1RB1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LE_1RB0RB_0LF0RA_1LB1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_08 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RE_1LB0LB_0RF0LA_1RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LE_1RB0RB_0LF0RA_1LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_09 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_10 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_12 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA1LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA1LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10304_14 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LD0LA_0RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RD0RA_0LA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
