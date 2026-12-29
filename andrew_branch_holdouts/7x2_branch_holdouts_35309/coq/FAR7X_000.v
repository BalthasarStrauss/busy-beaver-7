(* FAR7X_000.v — 25 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 0) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_00 : ~halts (TM_from_str "1RB---_0LC1RA_1RE0LD_1LC1RB_0RF1RE_1RG1LF_1RD0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_0RC1LA_1LE0RD_1RC1LB_0LF1LE_1LG1RF_1LD0LD") (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_01 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1RC_0RB0LD_0RF1RG_1RB1LA_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_0RC1LE_1RD1LC_0LB0RD_0LF1LG_1LB1RA_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_02 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1RC_0RB0LD_0RF1RG_1RB1LA_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_0RC1LE_1RD1LC_0LB0RD_0LF1LG_1LB1RA_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1RC_0RB0LD_0RF1RG_1RB1LF_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_0RC1LE_1RD1LC_0LB0RD_0LF1LG_1LB1RF_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_0LC0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_1RE0RA_1LB1RF_0LC1LG_0RC0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_0LE0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_1RE0RA_1LB1RF_0LC1LG_0RE0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_06 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RD_0RF1RG_1RB1LA_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RA_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_07 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RD_0RF1RG_1RB1LA_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RA_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_08 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RD_0RF1RG_1RB1LF_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RF_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_09 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RE_0RF1RG_1RB1LA_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LE_0LF1LG_1LB1RA_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RE_0RF1RG_1RB1LA_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LE_0LF1LG_1LB1RA_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_11 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RE_0RF1RG_1RB1LF_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1LE_0LF1LG_1LB1RF_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_12 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1LF0RE_0RF0RA_1RC0LG_1LC0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1RF0LE_0LF0LA_1LC0RG_1RC0RC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_13 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1LF0RE_0RF1LA_1RC0LG_1LC0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1RF0LE_0LF1RA_1LC0RG_1RC0RC") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1LF0RE_0RF1RA_1RC0LG_1LC0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1RF0LE_0LF1LA_1LC0RG_1RC0RC") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_15 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LE1RF_1LC0RA_1RD1RG_0RF1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_0RE1LF_1RC0LA_1LD1LG_0LF1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_0RE1LC_0RA1RC_1RA0LF_---0RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LF_0LE1RC_0LA1LC_1LA0RF_---0LE") (RNGS_mod_FAR 40000 20000 6 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_0RE1LC_0RC1RC_1RA0LF_---0RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LF_0LE1RC_0LC1LC_1LA0RF_---0LE") (RNGS_mod_FAR 20000 10000 5 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_0RE1LC_1LE1RC_1RA0LF_---0RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LF_0LE1RC_1RE1LC_1LA0RF_---0LE") (RNGS_mod_FAR 40000 20000 6 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_19 : ~halts (TM_from_str "1RB0LC_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RC_1LC1RB_0RD0LG_1LF1RE_---1RF_1RC0RF_1LA1LG") (RNGS_mod_FAR 20000 10000 3 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LE_1LA0LC_1RD0RF_0RG---_1RB1RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0RE_1RA0RC_1LD0LF_0LG---_1LB1LE") (NG_QSym_FAR 20000 10000 5 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_000_21 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RB_1LE---_0LF0RF_1RG0LB_0RG1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LB_1RE---_0RF0LF_1LG0RB_0LG1LC") (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_cr_FAR mir=True *)
Lemma far7x_000_22 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LC_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RC_1LE---_1RF1RE_0LA0RE_1LG0LF") (NG_cr_FAR 20000 10000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RE_1LB1LD_---1RF_0LF0RB_0RA1LG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LE_1RB1RD_---1LF_0RF0LB_0LA1RG") (RNGS_mod_FAR 20000 10000 5 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1RF_1LE0LD_1LG0LA_0LF1RA_---1LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1LF_1RE0RD_1RG0RA_0RF1LA_---1RC") (RNGS_mod_FAR 20000 10000 3 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
