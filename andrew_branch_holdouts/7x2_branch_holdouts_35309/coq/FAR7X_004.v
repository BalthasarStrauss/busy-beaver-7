(* FAR7X_004.v — 25 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 4) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_004_00 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1LE_1LB0LB_1RF0RC_1RG0RE_0RA0RD") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0LD_1LB1LG_1RF0RF_0RD0LE_0RE1LA") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_02 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0LD_0RB0LF_0LF0LB_1RD0RD_0RF0LA") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_03 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LB_1LE1LG_1LF0LC_0LB0LD_0RB1LA") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RWL_mod_QSym_FAR mir=False *)
Lemma far7x_004_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0RA_0LE1LG_1LF0LF_1RA1LE_---0LD") c0.
Proof. apply (prove_far7x_orig _ (RWL_mod_QSym_FAR 20000 10000 0 2 0 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_05 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0LA---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_06 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0LD---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_07 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0LE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_08 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0LF---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_09 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0RA---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_10 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_0RC---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_11 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_1LA---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_12 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA0LG_1RC---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_13 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_0LB---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_14 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_0LD---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_15 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_0LE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_16 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_0RD---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_17 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_1LC---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_18 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_1RA---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_19 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA1LG_1RD---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_20 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA0LB_0RE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_21 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA0LE_0RE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_22 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA1LC_0RE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_23 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA1LD_0RE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=False *)
Lemma far7x_004_24 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA1RE_0RE---") c0.
Proof. apply (prove_far7x_orig _ (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
