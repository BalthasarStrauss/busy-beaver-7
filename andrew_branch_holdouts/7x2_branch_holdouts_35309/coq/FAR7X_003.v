(* FAR7X_003.v — 25 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 3) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_1LA0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_1RA0LC") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_1LC0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_1RC0LC") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1RC_0RB0LD_0RA1RG_1RB---_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1LC_0LB0RD_0LA1LG_1LB---_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_03 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1RC_0RB0LD_0RA1RG_1RB---_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1LC_0LB0RD_0LA1LG_1LB---_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0LB1RD_0RA1RG_1RB---_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0RB1LD_0LA1LG_1LB---_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0LB1RD_0RA1RG_1RB---_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0RB1LD_0LA1LG_1LB---_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0LB1RE_0RA1RG_1RB---_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0RB1LE_0LA1LG_1LB---_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0LB1RE_0RA1RG_1RB---_0RE1RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0RB1LE_0LA1LG_1LB---_0LE1LF") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0LB1RE_0RA1RG_1RD---_0RE1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0RB1LE_0LA1LG_1LD---_0LE1LA") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD1LB_---0RE_0LG0RF_0RC0RB_0LA1LE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD1RB_---0LE_0RG0LF_0LC0LB_0RA1RE") (NG_QSym_FAR 20000 10000 4 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_10 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_0RB1RG_0RC1RA_---0LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_0LB1LG_0LC1LA_---0RD") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD1RG_1LE0LD_0RF1LD_---0RC_0RA1RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LE_0LC1LB_1LD1LG_1RE0RD_0LF1RD_---0LC_0LA1LB") (RNGS_mod_FAR 20000 10000 3 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_12 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0LE_1LF0LC_1RD0RG_1RB0LD_0RA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0RE_1RF0RC_1LD0LG_1LB0RD_0LA---") (NG_QSym_FAR 20000 10000 5 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LB_0RE1RG_1LB1RF_1RC0LC_0RA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA1RB_0LE1LG_1RB1LF_1LC0RC_0LA---") (NG_QSym_FAR 20000 10000 4 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_14 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1RG_1LE0LD_0RF1LD_---0RC_0RA1RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD1LG_1RE0RD_0LF1RD_---0LC_0LA1LB") (RNGS_mod_FAR 20000 10000 5 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_15 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_0RE1RF_1LB1LF_0RA---_1RC0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_0LE1LF_1RB1RF_0LA---_1LC0RC") (NG_QSym_FAR 20000 10000 5 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_16 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LF0RD_0RE---_1LB1LA_0RB0LF_0RA1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0RC1LA_1RF0LD_0LE---_1RB1RA_0LB0RF_0LA1LC") (RNGS_mod_FAR 40000 20000 6 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_17 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LF0RD_1RE---_1LF1RA_0RB0LF_0RA1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0RC1LA_1RF0LD_1LE---_1RF1LA_0LB0RF_0LA1LC") (RNGS_mod_FAR 40000 20000 6 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_18 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LF0RD_1RE---_1LF1RA_0RB0LF_0RA1RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0RC1LA_1RF0LD_1LE---_1RF1LA_0LB0RF_0LA1LD") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_19 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_0RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_0LE---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_20 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_0RF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_0LF---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_21 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1RB---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_22 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1RC---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_003_23 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1RE---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_003_24 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RA1RD_1RE0RD_1LF0LE_1RG1LE_---1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1RC1LC_1LA1LD_1LE0LD_1RF0RE_1LG1RE_---1LC") (RNGS_mod_FAR 20000 10000 4 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
