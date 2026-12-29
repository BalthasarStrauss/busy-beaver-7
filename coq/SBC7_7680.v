(* SBC7_7680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_00 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RF_0RA---_0RD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LF_0LA---_0LD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_01 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RF_0RA---_1LB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LF_0LA---_1RB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_02 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RF_1RF---_0LG0LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LF_1LF---_0RG0RF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_03 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RG_1RF---_0LD---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LG_1LF---_0RD---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_04 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA1RC_0RA0LF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA1LC_0LA0RF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_05 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA1RE_0RA0LF_---0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA1LE_0LA0RF_---0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_06 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA1RF_0RA---_0LA0LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA1LF_0LA---_0RA0RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_07 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA1RF_0RA---_0LF0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA1LF_0LA---_0RF0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_08 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RE_0RF0LG_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LE_0LF0RG_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_09 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RF_1RF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LF_1LF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_10 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RF_1RF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LF_1LF---_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_11 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RF_1RF---_1RB0LG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LF_1LF---_1LB0RG_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_12 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RG_0RF---_0LD1RB_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LG_0LF---_0RD1LB_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_13 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RG_0RF---_0LD1RB_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LG_0LF---_0RD1LB_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7680_14 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1RB_0LA0RE_0RD0LF_0LG---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1LB_0RA0LE_0LD0RF_0RG---_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
