(* FAR7X_002.v — 25 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 2) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE1RG_0RD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB0RD_1RC0RD_0LA1LF_0LE1LG_0LD---") (RNGS_mod_FAR 40000 20000 4 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE1RG_1RC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB0RD_1RC0RD_0LA1LF_0LE1LG_1LC---") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD0RC_0RB1LD_0LA1LF_0LE1LG_1LB---") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RE_0RA1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD0RC_0RB1LE_0LA1LF_0LE1LG_1LB---") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LB0RC_0LA1LF_0LE1LG_0LC---") (RNGS_mod_FAR 40000 20000 4 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_05 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_0LE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LE_1LF0RC_0RD0LG_0LA1LF_0RE---") (RNGS_mod_FAR 40000 20000 6 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_06 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1LB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LE_1LF0RC_0RD0LG_0LA1LF_1RB---") (RNGS_mod_FAR 40000 20000 6 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_07 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_0LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LE_1LF0RC_0RD1LG_0LA1LF_0RC---") (RNGS_mod_FAR 40000 20000 6 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_08 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_0LD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LE_1LF0RC_0RD1LG_0LA1LF_0RD---") (RNGS_mod_FAR 40000 20000 6 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_09 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_1RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LE_1LF0RC_0RD1LG_0LA1LF_1LE---") (RNGS_mod_FAR 40000 20000 6 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_10 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA0LA_0RF1RG_1RA0LD_1RC0RF") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1RA0RA_0LF1LG_1LA0RD_1LC0LF") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_0LG0LC_---0RC") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_0LG0LC_---1LC") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0LG_---1RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0RG_---1LE") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---0RC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_15 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---0RD") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---1RD") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_17 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---1LB") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_18 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---1LC") (RNGS_mod_FAR 20000 10000 2 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_19 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---1LE") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_0LA0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RF_0LC1LG_1LB---_0RA0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_21 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_0LC0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RF_0LC1LG_1LB---_0RC0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_22 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_0LA0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_0RA0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_23 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_0LC0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_0RC0LC") (RNGS_mod_FAR 40000 20000 2 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_002_24 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA1LF_0RC1RG_0LD---_0RE0RC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA1RF_0LC1LG_0RD---_0LE0LC") (RNGS_mod_FAR 20000 10000 2 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
