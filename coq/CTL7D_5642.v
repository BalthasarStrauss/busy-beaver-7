(* CTL7D_5642.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5642) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LG0LE_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_1LB0RF_0LB1RD_1RG0RE_1RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_0RA0LD_0RF0RB_1RA0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_0LA0RD_0LF0LB_1LA0RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1LD_1LA0LG_0LF0RF_1LG1RF_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE1RD_1RA0RG_0RF0LF_1RG1LF_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB1LE_0LD0RF_0RA1RC_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RB1RE_0RD0LF_0LA1LC_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1RE0LB_1RF0RC_1LG0LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RA0RD_1LE0RB_1LF0LC_1RG0RD_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RE1LD_0LE0LF_0RA0RG_0LB1LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LE1RD_0RE0RF_0LA0LG_0RB1RF_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_0LC0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_0LE1RF_0LA1LE_0RC0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB1LG_1LA0RG_0RB1RB_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB1RG_1RA0LG_0LB1LB_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_08 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_0LE0LF_1RA0LC_1RB0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB1RD_0RE0RF_1LA0RC_1LB0LG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_09 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LF_1RE0RG_1LB1RD_1LB0LB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1RF_1LE0LG_1RB1LD_1RB0RB_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_10 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1LE1LG_0LE1RA_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_1RE1RG_0RE1LA_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1RF0LE_0LG0LD_0RD0LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1LF0RE_0RG0RD_0LD0RC_0LF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_12 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1RF0LE_1LG0RA_0RE1RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1LF0RE_1RG0LA_0LE1LE_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_0RE0RB_1LA1RF_1RD0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LE_0LE0LB_1RA1LF_1LD0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_14 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LG_0RB0LE_0LC1RF_0LC1LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RG_0LB0RE_0RC1LF_0RC1RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_15 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE1RA_0LF0LC_0RG1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD0LB_0RE1LA_0RF0RC_0LG1RF_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_16 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LB0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RB0RG_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5642_17 : ~halts (TM_from_str "1RB0LA_0LC1RG_0RF0RD_1LE1RF_1LC1LA_0RE1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LG_0LF0LD_1RE1LF_1RC1RA_0LE1LD_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5642_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1LF1RE_0RB0RG_1RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_1RF1LE_0LB0LG_1LG1LA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_19 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA0LD_0RE1LF_0RB---_0LG1LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA0RD_0LE1RF_0LB---_0RG1RE_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_20 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_21 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE1LF_0RF1LB_0RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LB_1LF1RD_1RE1RF_0LF1RB_0LA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_22 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD---_0RE1RF_1LC0LG_1LG1RF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD---_0LE1LF_1RC0RG_1RG1LF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_23 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD0RB_1LD0LE_1LA0LG_1LF1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD0LB_1RD0RE_1RA0RG_1RF1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5642_24 : ~halts (TM_from_str "1RB0LB_0RC0RG_0RD1RG_0RE---_1LF1LA_1LE0LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0LD1LG_0LE---_1RF1RA_1RE0RA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
