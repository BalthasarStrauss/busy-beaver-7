(* CTL7D_5337.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5337) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_00 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0RG_0LF0LE_1RA0LF_1LB1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0RD0LG_0RF0RE_1LA0RF_1RB1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5337_01 : ~halts (TM_from_str "1RB0LC_0RC1LB_1LD1RF_1LE1LG_1RC1LA_0RB1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RB_1RD1LF_1RE1RG_1LC1RA_0LB1LC_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_02 : ~halts (TM_from_str "1RB0LC_0RC1RC_1RD1RA_1RE0RG_1LF1LE_1LB0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1LD1LA_1LE0LG_1RF1RE_1RB0RE_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_1RA---_0RE1LB_0RA0RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_1LA---_0LE1RB_0LA0LG_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5337_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LA1RD_0LF0RE_1RC1RF_1RG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RA1LD_0RF0LE_1LC1LF_1LG1RC_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_05 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RE_0RA1LD_1RF1LB_1RG1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD0LE_0LA1RD_1LF1RB_1LG1LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5337_06 : ~halts (TM_from_str "1RB0LC_1RC0LG_0LD0RB_0LF1RE_1LA---_1RA1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_0RD0LB_0RF1LE_1RA---_1LA1RE_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_07 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0RD_1RE0LA_0RG0RF_1LF0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA0LD_1LE0RA_0LG0LF_1RF0LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_08 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_0LF1LD_0RA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_0RF1RD_0LA---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_09 : ~halts (TM_from_str "1RB0LD_0LC0LA_1RF1RD_1RE0LA_0RC1RG_1LF1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RA_1LF1LD_1LE0RA_0LC1LG_1RF1RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LE_1LE0RG_0RC1LA_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RE_1RE0LG_0LC1RA_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RF_1LE1LE_1LA1LE_---0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LF_1RE1RE_1RA1RE_---0LG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5337_12 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1LD_0LE0RA_0RF1RG_1LB0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LG1RD_0RE0LA_0LF1LG_1RB0RB_0LD0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5337_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LB_1LG1LE_1RF0RA_0LE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RB_1RG1RE_1LF0LA_0RE1LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_14 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_0RC1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_0LC1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_15 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RE0RD_1LA1RC_0LF0RF_1LG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LE0LD_1RA1LC_0RF0LF_1RG---_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_17 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RE0RD_1LA1RC_0LF1RG_1LF0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LE0LD_1RA1LC_0RF1LG_1RF0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LF_0RE0LE_1RG0LF_0RB0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0RF_0LE0RE_1LG0RF_0LB0RA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_19 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1RF0LE_0RF---_0LG0LB_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LB_1LF0RE_0LF---_0RG0RB_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_20 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RF_---0LE_0LC1LG_1RB0LA_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LF_---0RE_0RC1RG_1LB0RA_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5337_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1RE0LC_0RA0LF_---1LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1LE0RC_0LA0RF_---1RG_0RD1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5337_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RF_1LA1LD_1LF0LE_1RG0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LF_1RA1RD_1RF0RE_1LG0LB_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RB_0LE0LC_1LA1RE_1RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LB_0RE0RC_1RA1LE_1LB0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5337_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_0LF0LB_1RA---_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_0RF0RB_1LA---_0RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
