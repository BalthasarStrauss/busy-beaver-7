(* CTL7D_6227.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6227) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_00 : ~halts (TM_from_str "1RB0RE_0LC1LG_---1LD_1LE1LC_1RF0LE_1RA0LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RG_---1RD_1RE1RC_1LF0RE_1LA0RB_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0RA1LG_1LB1RE_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0LA1RG_1RB1LE_1LA0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_02 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RA0LE_1LF1LG_1RB1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LA0RE_1RF1RG_1LB1RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RA0LE_1LF1LG_1RB1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LA0RE_1RF1RG_1LB1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_1RF0LE_1LF1LG_1RB1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_1LF0RE_1RF1RG_1LB1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LD_1RE0LF_0LC1LG_1LA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD1RD_1LE0RF_0RC1RG_1RA1RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD0RC_0RE0LG_1LF---_0LF1LA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0LD0LC_0LE0RG_1RF---_0RF1RA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_08 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1LA0LC_0LF1RA_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_1RA0RC_0RF1LA_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6227_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB0RC_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB0LC_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6227_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1RC_1LF0LE_1LE0LD_1RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD1LC_1RF0RE_1RE0RD_1LA1RG_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6227_11 : ~halts (TM_from_str "1RB0RG_0LC---_1LE1LD_1RE0LG_0RF0RE_1RA1LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE1RD_1LE0RG_0LF0LE_1LA1RC_0RG1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6227_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RF_1LB0LD_1LD1LG_1RA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LF_1RB0RD_1RD1RG_1LA---_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LF1LD_1RD0LE_0RB0LE_0RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RF1RD_1LD0RE_0LB0RE_0LA1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_15 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RE_0RA0LE_0LD0LF_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LE_0LA0RE_0RD0RF_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_16 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RE_0RA0LE_0LD0LF_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LE_0LA0RE_0RD0RF_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_17 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LF0RD_1LE0RC_0LF1LB_1LG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1RF0LD_1RE0LC_0RF1RB_1RG1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LF_1LE0LA_---1LA_0RG1LF_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RF_1RE0RA_---1RA_0LG1RF_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_20 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1LF_1LE1LG_0LE1RA_1RD0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1RF_1RE1RG_0RE1LA_1LD0LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_21 : ~halts (TM_from_str "1RB1LB_0RC0RG_0RD1LF_1LE---_0LE1RA_1LF1RA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0LD1RF_1RE---_0RE1LA_1RF1LA_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_22 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LE1LD_1RE0LF_0RF0RE_0LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RE1RD_1LE0RF_0LF0LE_0RG0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6227_23 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RC_1LF0LE_0RE1RB_0LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD0LC_1RF0RE_0LE1LB_0RD1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6227_24 : ~halts (TM_from_str "1RB1LC_0LC0LC_---0RD_1LE1LA_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RC_---0LD_1RE1RA_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
