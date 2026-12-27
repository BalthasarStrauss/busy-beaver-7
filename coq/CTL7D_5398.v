(* CTL7D_5398.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5398) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_00 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0RC1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0LC1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_01 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RG0RB_1RF0LC_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LG0LB_1LF0RC_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_02 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RE0RB_1RF0RG_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LE0LB_1LF0LG_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_03 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RF0RB_0LC0RG_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LF0LB_0RC0LG_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_04 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD0LB_1RE0RF_0RA---_0LC1RG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0RD0RB_1LE0LF_0LA---_0RC1LG_0LD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_05 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA0RD_1RG1LA_1RF1RC_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RA0LD_1LG1RA_1LF1LC_1RA1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LA0RD_0RE1LD_---1LA_1RG1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RA0LD_0LE1RD_---1RA_1LG1LC_1RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_1RE1LD_1RB0LA_---0RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1RD_1LE1RD_1LB0RA_---0LG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LG_0RE0LD_1RF1RB_1LA1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RG_0LE0RD_1LF1LB_1RA1LE_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_09 : ~halts (TM_from_str "1RB1LC_1RC1LC_0LA0RD_1RE1LD_---0RF_1RG1RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RC_0RA0LD_1LE1RD_---0LF_1LG1LC_1RB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_10 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LE1LD_0RA0LA_---1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LF_1RE1RD_0LA0RA_---1LG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LE1LD_1LE0LA_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LF_1RE1RD_1RE0RA_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_12 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD---_1LA0RE_1LE0LF_1RG1LF_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD---_1RA0LE_1RE0RF_1LG1RF_0LD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RF_1LE1LD_0RD0LA_---0RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LF_1RE1RD_0LD0RA_---0LG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1RF_1LE1LD_0RA0LA_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1LF_1RE1RD_0LA0RA_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_15 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RB_1RD0LE_1LF0RA_---1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LB_1LD0RE_1RF0LA_---1RG_0RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_16 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RG0LD_1RE0LA_1RF0RA_---1LD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_0LG0RD_1LE0RA_1LF0LA_---1RD_1RE1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_17 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RF_1RE0RA_0LA1LE_1LG0RC_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LF_1LE0LA_0RA1RE_1RG0LC_0LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_18 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RF_1RE0RA_0LA1LE_1LG0RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LF_1LE0LA_0RA1RE_1RG0LC_1LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_19 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RE_0LF1LC_0LE0RB_0RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA1LE_0RF1RC_0RE0LB_0LG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_20 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1LF_1LG1RE_---0RF_1LC1RB_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1RF_1RG1LE_---0LF_1RC1LB_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LE1LE_0LF1RA_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RE1RE_0RF1LA_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1RB1LE_0LF1RA_0RD0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1LB1RE_0RF1LA_0LD0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5398_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RB_0LE1LE_0LF1RA_0RA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LB_0RE1RE_0RF1LA_0LA0LD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5398_24 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RF0RD_0LE1RC_1LA0LE_0RG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LF0LD_0RE1LC_1RA0RE_0LG0LD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
