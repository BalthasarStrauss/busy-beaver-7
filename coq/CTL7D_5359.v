(* CTL7D_5359.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5359) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LB_1LA1RF_1RD1LC_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RB_1RA1LF_1LD1RC_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RA_0LA---_1RG1LF_0LE0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LA_0RA---_1LG1RF_0RE0RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5359_02 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LD1RD_1LE0RA_1RC0LF_0RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RD1LD_1RE0LA_1LC0RF_0LB1LG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_03 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LA0LD_0RB1RG_---0LF_0RF1RC_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RA0RD_0LB1LG_---0RF_0LF1LC_0LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_0RF1RE_0RG0RC_1LA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LF_0LF1LE_0LG0LC_1RA0LD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_05 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RA_1LE---_1LF1RE_1LB1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD0LA_1RE---_1RF1LE_1RB1RF_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_06 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LG_1RE0RA_0LF1RA_1LC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_0LD0RG_1LE0LA_0RF1LA_1RC1RE_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_07 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_1RF0RF_1LA0LG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_1LF0LF_1RA0RG_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LE_1RE1RF_0LA1LA_---1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RE_1LE1LF_0RA1RA_---1LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_09 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LD1LD_0RE0LA_1RF1RA_1RG0RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LA_0RD1RD_0LE0RA_1LF1LA_1LG0LF_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_10 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD1RG_1LE1LF_---1RF_1LB0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_1LD1LG_1RE1RF_---1LF_1RB0RD_1LG0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0LF_1LA1RE_1RB1RD_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0RF_1RA1LE_1LB1LD_1RF1RG_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_12 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD0RE_0LE0RA_1LB1RF_1LB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RC_1RD0LE_0RE0LA_1RB1LF_1RB0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_13 : ~halts (TM_from_str "1RB1LC_1LC0RC_0RE1RD_1RG1LE_0RF0LF_0LD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_0LE1LD_1LG1RE_0LF0RF_0RD0RA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_14 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RG0RB_1RF0LC_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LG0LB_1LF0RC_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_15 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1LC0RB_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1RC0LB_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_16 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RC0RB_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LC0LB_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_17 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD0LB_1RE0RF_0RA---_0LC1RG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0RD0RB_1LE0LF_0LA---_0RC1LG_0LD1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_18 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD1RF_1RE0RA_0LA0RG_---0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD1LF_1LE0LA_0RA0LG_---0RG_0RB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_19 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA0RD_1RG1LA_1RF1RC_1LG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RA0LD_1LG1RA_1LF1LC_1RG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_20 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RG_0RE0LD_1RF1RB_1LA1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LG_0LE0RD_1LF1LB_1RA1LE_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LG_0RE0LD_1RF1RB_1LA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RG_0LE0RD_1LF1LB_1RA1LE_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_22 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LD0LC_1LA0LF_0RB1RE_0LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1RD0RC_1RA0RF_0LB1LE_0RG0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5359_23 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD0RE_0LA1RF_1LE0LB_1RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD0LE_0RA1LF_1RE0RB_1LG0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5359_24 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD1RE_0LE1LF_1LA1RF_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD1LE_0RE1RF_1RA1LF_1RG0LE_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
