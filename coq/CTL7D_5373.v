(* CTL7D_5373.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5373) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD1RG_1LE1LF_1LB0LB_1LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD1LG_1RE1RF_1RB0RB_1RA1RF_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_01 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0RB_0LE0LA_1LA0LB_0LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LD0LB_0RE0RA_1RA0RB_0RG1RD_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_---1LD_0LE1RF_1LA1LG_0RA1RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_---1RD_0RE1LF_1RA1RG_0LA1LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LD_1LA1LG_0RA1LB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE1RD_1RA1RG_0LA1RB_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA1LD_0LE1LD_1LA0LG_0RA---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA1RD_0RE1RD_1RA0RG_0LA---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA1RD_1LC1LE_---0LB_0RC0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA1LD_1RC1RE_---0RB_0LC0RG_1LC1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE1RD_1RG1LE_0RF0LF_0LD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LE1LD_1LG1RE_0LF0RF_0RD0RA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RF1LA_0RB1RE_1RA1RB_1LG1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LF1RA_0LB1LE_1LA1LB_1RG1RB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_0RB1RE_1RA1RB_0LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RC1RA_0LB1LE_1LA1LB_0RG1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1RC1LE_0RF0LF_0LD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1LD_1LC1RE_0LF0RF_0RD0RA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RE1RE_1LF1RB_1LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LE1LE_1RF1LB_1RG0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1RB_1LE1LA_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1LB_1RE1RA_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_12 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1RF_1LE1LA_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1LF_1RE1RA_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LE0LC_0RA0LD_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RE0RC_0LA0RD_1RA1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LE0LC_0RE0RF_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RE0RC_0LE0LF_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_15 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RG_1LA1RF_1LE1RF_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1LG_1RA1LF_1RE1LF_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_16 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD0RF_1LG1LE_1LA1LB_0LD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD0LF_1RG1RE_1RA1RB_0RD1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_17 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RD_0RA1RB_0LA0LA_1LE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LD_0LA1LB_0RA0RA_1RE1RG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_18 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0RA_1LE1RG_1LF0LD_0RB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD0LA_1RE1LG_1RF0RD_0LB0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1RE0LE_1LA1LF_0LE0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LB_1LE0RE_1RA1RF_0RE0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_20 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RE1RD_1LC1RE_0RF1RB_1LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LE1LD_1RC1LE_0LF1LB_1RG---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_21 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LB0RE_1RF1RC_1LF1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---1LD_1RB0LE_1LF1LC_1RF1LG_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5373_22 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LB0RE_1RF1RC_1LG1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---1LD_1RB0LE_1LF1LC_1RG1RG_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5373_23 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0RD_1LA1RC_1RD1RF_---1RE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE0LD_1RA1LC_1LD1LF_---1LE_0RB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5373_24 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB1LD_1RA1RF_0RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB0LE_1RB1RD_1LA1LF_0LG1RF_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
