(* CTL7D_5283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5283_00 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD1LE_0LA1LG_1LD0LF_0LB0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD1RE_0RA1RG_1RD0RF_0RB0LF_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0LE_1LB0LA_1RA1LE_0RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0LD0RE_1RB0RA_1LA1RE_0LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_1LD1RC_1RA1LE_0RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RE_1RD1LC_1LA1RE_0LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5283_03 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0RG_0LF0LE_0LD1LE_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0LG_0RF0RE_0RD1RE_1RG---_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_04 : ~halts (TM_from_str "1RB1LC_1RC1RG_1RD0RC_1LE1RD_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1LD0LC_1RE1LD_1LA0RF_0RE1RF_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5283_05 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF1LG_0RB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF1RG_0LB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD1RA_1LE0LA_0LF0LE_0RB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD1LA_1RE0RA_0RF0RE_0LB0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_07 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD1RD_1LE0RG_0LA1LF_1LA---_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD1LD_1RE0LG_0RA1RF_1RA---_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_08 : ~halts (TM_from_str "1RB1LD_0RC1LC_1RD0LA_1LB0LE_0LF0RF_0LG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_1LD0RA_1RB0RE_0RF0LF_0RG1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RG_1LA0LA_1RF1RB_0LA---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LG_1RA0RA_1LF1LB_0RA---_0RF0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_10 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LE0RA_0RB1RG_0RF0LB_1RC1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1RE0LA_0LB1LG_0LF0RB_1LC1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5283_11 : ~halts (TM_from_str "1RB1LD_1LC0RG_---0LD_0LE0LG_0RF1LB_1RA1RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---0RD_0RE0RG_0LF1RB_1LA1LG_1LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_12 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE0RA_0RE---_0RF0LB_1RC1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1RE0LA_0LE---_0LF0RB_1LC1LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RE1LE_0LB0LA_1LG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LE1RE_0RB0RA_1RG1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1LF_0RE0RA_0LE1LC_0RB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1RF_0LE0LA_0RE1RC_0LB0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_15 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_---1RA_1RF0LA_1LC0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_---1LA_1LF0RA_1RC0LG_1LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_16 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_1RG1RA_1RF0LA_1LC0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_1LG1LA_1LF0RA_1RC0LD_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_17 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LB1RD_1RE1LA_1LF0RD_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RB1LD_1LE1RA_1RF0LD_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA---_0LC0RF_0LG0RF_0LB0RA_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA---_0RC0LF_0RG0LF_0RB0LA_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_19 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1RE1RF_1LA1LE_---0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1LE1LF_1RA1RE_---0LG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_20 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RG1RE_1RF0RF_1RB1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LG1LE_1LF0LF_1LB1RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5283_21 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1LD_0RA0LC_0LF---_0LC1LF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1RD_0LA0RC_0RF---_0RC1RF_0RD0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_22 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1LA_1RF0RB_1LA0LB_---0RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1RA_1LF0LB_1RA0RB_---0LG_1RC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5283_23 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD---_1LA0RE_1LF0RF_1LG1LC_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD---_1RA0LE_1RF0LF_1RG1RC_0RB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5283_24 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RG_0LA0RG_---1LF_1LD0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LG_0RA0LG_---1RF_1RD0RG_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
