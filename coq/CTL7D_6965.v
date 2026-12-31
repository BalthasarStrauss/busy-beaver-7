(* CTL7D_6965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_00 : ~halts (TM_from_str "1RB---_0LC0RE_0LE1LD_1LC1RF_1RA1RB_0RF1RG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RE1RD_1RC1LF_1LA1LB_0LF1LG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_01 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RG_1LE1RA_0LF0LE_1LB0RD_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LG_1RE1LA_0RF0RE_1RB0LD_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_1RE0LF_1LD1RC_1LB0RA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_1LE0RF_1RD1LC_1RB0LA_1RA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RD_1LE0LG_1RF1LA_0LE1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LD_1RE0RG_1LF1RA_0RE1RG_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_1LF0LE_1RF1LG_0RB1LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_1RF0RE_1LF1RG_0LB1RA_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_0LB1RE_0LG0RF_1LE0RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_0RB1LE_0RG0LF_1RE0LB_1RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LD_1RB0LF_1LE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RD_1LB0RF_1RE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_07 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LE_1LE0RB_1LF1LG_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RE_1RE0LB_1RF1RG_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LB_0RC0RE_1LF1LG_0LF1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RB_0LC0LE_1RF1RG_0RF1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_09 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RG_0LE1RA_1LF0LF_0RB1LE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LG_0RE1LA_1RF0RF_0LB1RE_0RD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_10 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LG_0LE0RE_1LB0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD1RG_0RE0LE_1RB0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE---_1RF0LC_0RF1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE---_1LF0RC_0LF1LG_1RC0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE1LA_1RF---_0RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE1RA_1LF---_0LF1LG_1RD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_13 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_0RE1LA_1RG0LF_0LE---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_0LE1RA_1LG0RF_0RE---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_14 : ~halts (TM_from_str "1RB0LA_1LC0LF_---0LD_0LE1RG_1LF0LC_1RC1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_---0RD_0RE1LG_1RF0RC_1LC1RA_0LG1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE---_1RF0RB_1LE0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE---_1LF0LB_1RE0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG0LD_1LA---_1LF0LG_0LF1RC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LG0RD_1RA---_1RF0RG_0RF1LC_0RD0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_17 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LD_0RE1LG_1RB---_1RA0LC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LD0RD_0LE1RG_1LB---_1LA0RC_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_18 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_1LA1RE_0RB0RF_0LE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RD_1RA1LE_0LB0LF_0RE0LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_19 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0RD_1LC1LE_1LF1LD_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0LD_1RC1RE_1RF1RD_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_20 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC1LF_1RF0RG_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC1RF_1LF0LG_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_21 : ~halts (TM_from_str "1RB0LC_0LA1LG_0RD0LE_1RE1RD_1LA1RF_1LC0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RG_0LD0RE_1LE1LD_1RA1LF_1RC0LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6965_22 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LG_0LE0LF_1LA0LF_1LA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0RG_0RE0RF_1RA0RF_1RA1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6965_23 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LF_0LE1LA_1RE1LF_0LG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RF_0RE1RA_1LE1RF_0RG0LF_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6965_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RA0LD_1RE0LB_0RF0LA_1LB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LA0RD_1LE0RB_0LF0RA_1RB0LC_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
