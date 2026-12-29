(* FAR7X_006.v — 22 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 6) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_00 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LC1RF_1LB1LC_1RG1RA_1RE0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RC1LF_1RB1RC_1LG1LA_1LE0LD") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_01 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF0RC_1LD1RG_0RA0LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LB_1LE1RF_1LF0LC_1RD1LG_0LA0RD") (RNGS_mod_FAR 30000 15000 10 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_02 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF1LC_1LD1RG_0RA0LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LB_1LE1RF_1LF1RC_1RD1LG_0LA0RD") (RNGS_mod_FAR 30000 15000 10 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1RG1RA_0LC0RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1LG1LA_0RC0LE") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RG_1LB1LC_---0RF_1LF1RC_1RA0LG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LG_1RB1RC_---0LF_1RF1LC_1LA0RG") (RNGS_mod_FAR 30000 15000 7 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RG_1LB1LC_---0RF_1LG1RC_1RA0LG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LG_1RB1RC_---0LF_1RG1LC_1LA0RG") (RNGS_mod_FAR 30000 15000 7 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_0RE1LC_1LF1RC_1RA0LF_---0RE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LF_0LE1RC_1RF1LC_1LA0RF_---0LE") (RNGS_mod_FAR 30000 15000 11 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_07 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE0LF_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD0LF_1RE0RF_0RA0RB_0LC0LA_---0RD") (RNGS_mod_FAR 80000 35000 3 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_1RG0LC_0LF---_1LG1RA_1RF0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LE_1LG0RC_0RF---_1RG1LA_1LF0LD") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RD_1LC1RB_0RD0LG_1LF1RE_---1RF_1RC0RF_1LA1LG") (RNGS_mod_FAR 40000 20000 3 3200 2 8 3 16 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_10 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RE_1RG0LC_0LF---_1LG1RA_1RF0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0LE_1LG0RC_0RF---_1RG1LA_1LF0LD") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_0LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_0RC---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_0LE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_0RE---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_1LB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_1RB---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_1RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_1LE---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RE_1RG0LC_0LF---_1LG1RA_1RF0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LE_1LG0RC_0RF---_1RG1LA_1LF0LD") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1RA") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_1LG0LC_---1LA") (RNGS_mod_FAR 40000 20000 2 3200 1 2 4 16 2)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LD_1LC1RB_0RD0LG_1LF1RE_---1RF_1RC0RF_1LA1LG") (RNGS_mod_FAR 40000 20000 3 3200 2 2 4 16 2)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_18 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RE_1RG0LC_0LF---_1LG1RA_1RF0RD") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LE_1LG0RC_0RF---_1RG1LA_1LF0LD") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_19 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_0LE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_0RE---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_20 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_1LE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_1RE---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_006_21 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_1RD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RE_1LE0RC_1LF0LD_1RE1LA_1LD---") (RNGS_mod_FAR 30000 15000 16 3200 2 6 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
