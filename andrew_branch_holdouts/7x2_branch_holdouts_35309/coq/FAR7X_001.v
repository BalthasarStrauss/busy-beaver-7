(* FAR7X_001.v — 25 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 1) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1RF_1LE0LD_1LG0LA_1RB1RA_---1LC") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1LF_1RE0RD_1RG0RA_1LB1LA_---1RC") (RNGS_mod_FAR 20000 10000 3 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_01 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1RD_1RE0RF_1LB0RA_1RG---_0RB0LE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1LD_1LE0LF_1RB0LA_1LG---_0LB0RE") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_02 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1RD_1RE1RF_1LB0RA_1RG---_0RB0LE") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1LD_1LE1LF_1RB0LA_1LG---_0LB0RE") (RNGS_mod_FAR 40000 20000 6 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_03 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD1RG_1LE0LD_0RF1LD_---0RC_0RA1RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LE_0LC1LB_1LD1LG_1RE0RD_0LF1RD_---0LC_0LA1LB") (RNGS_mod_FAR 20000 10000 4 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_001_04 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0RG_1LE0LD_1RA0LC_---0LA_1LD0RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD0LG_1RE0RD_1LA0RC_---0RA_1RD0LB") (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_05 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD1RG_1LE0LD_0RF1LD_---0RC_0RA1RB") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD1LG_1RE0RD_0LF1RD_---0LC_0LA1LB") (RNGS_mod_FAR 40000 20000 4 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_001_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0LD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0RD---") (CPS_LRU_QSym_FAR 20000 10000 0 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0RD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0LD---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0RF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0LF---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_001_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1LB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1RB---") (CPS_LRU_QSym_FAR 20000 10000 0 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1RC---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1RF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1LF---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0RA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0LA---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0RF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0LF---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1RC---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_15 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1LD---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1RD---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_16 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1LF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1RF---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_001_17 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_0LC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_0RC---") (CPS_LRU_QSym_FAR 20000 10000 0 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_18 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_0RC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_0LC---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_19 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_0RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_0LE---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=True *)
Lemma far7x_001_20 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1RA---") (CPS_LRU_QSym_FAR 20000 10000 0 2 0 2 4 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_21 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1RB---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_001_22 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA0LF_1LA0LE_1LE---") (NG_QSym_FAR 20000 10000 3 1 2 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_23 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_0RC1LE_1RD1LC_0LB0RD_0LA1LF_0LE1LG_1LB---") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_001_24 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE0RG_1RC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB0RD_1RC0RD_0LA1LF_0LE0LG_1LC---") (RNGS_mod_FAR 40000 20000 4 3200 1 4 3 16 1)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
