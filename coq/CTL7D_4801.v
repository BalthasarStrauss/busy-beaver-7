(* CTL7D_4801.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4801) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_00 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RG_1LB1RD_1LD0LF_0LG1LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LG_1RB1LD_1RD0RF_0RG1RE_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_01 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_0RA0LE_0LF0LF_1LB1LC_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_0LA0RE_0RF0RF_1RB1RC_0RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LB0LE_1LF1LD_0RC0LC_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RB0RE_1RF1RD_0LC0RC_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4801_03 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RE0LD_1LC0LG_1RD1RF_1RE---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LC_0LE0RD_1RC0RG_1LD1LF_1LE---_1RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4801_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_1RD1RG_1LE0RB_1LF0LE_1RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_1LD1LG_1RE0LB_1RF0RE_1LA0RD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4801_05 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RG1LD_0RE1LE_0LA1RF_0LF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LG1RD_0LE1RE_0RA1LF_0RF0LB_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_06 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_1RG0RE_0RF1RD_1LF1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD1RB_1LG0LE_0LF1LD_1RF1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RG0RD_1RA1LE_1LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LG0LD_1LA1RE_1RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_08 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LC1LD_1RF1LE_0LB1LF_1LA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RC1RD_1LF1RE_0RB1RF_1RA0LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_10 : ~halts (TM_from_str "1RB0LB_0LC0LA_---1LD_0RE0LA_1LA1LF_1RG1LD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_---1RD_0LE0RA_1RA1RF_1LG1RD_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_12 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1RE0LG_0LC1LE_---1RC_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1LE0RG_0RC1RE_---1LC_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_0LE1LF_1RF---_1LA0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE1RD_0RE1RF_1LF---_1RA0LG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_14 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE0LD_1LC0LC_1RG0RF_1RE1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE0RD_1RC0RC_1LG0LF_1LE1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_15 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE0LE_0LA1LD_0RD1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE0RE_0RA1RD_0LD1LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_16 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LC0LD_1RE0LF_1RA---_1RD0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RC0RD_1LE0RF_1LA---_1LD0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_17 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA0LF_1LA---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA0RF_1RA---_1RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_18 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD0LD_1LE1RG_0RE0LF_1LA---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1LD0RD_1RE1LG_0LE0RF_1RA---_0RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_19 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LE1RD_0RC0RE_1LF1LG_0LA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RE1LD_0LC0LE_1RF1RG_0RA1RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_20 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LE1RD_1LD0RE_1LF1LG_0LA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RE1LD_1RD0LE_1RF1RG_0RA1RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4801_21 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LC_1RE1RG_1RF1RD_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0RC_1LE1LG_1LF1LD_1RG0RB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_22 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA0LF_0RA0RC_0RG0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA0RF_0LA0LC_0LG0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4801_23 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RG0LD_1LE1LD_1LF---_0RA0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LG0RD_1RE1RD_1RF---_0LA0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4801_24 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LB0LG_1LA1LE_0RA1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_1RB0RG_1RA1RE_0LA1LA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
