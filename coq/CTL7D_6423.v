(* CTL7D_6423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6423_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_---0RB_1RE1RD_1LF1LA_0RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_---0LB_1LE1LD_1RF1RA_0LD0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_01 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RF0LF_0RB0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LF0RF_0LB0RE_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RG0LE_1LA1LF_0LC---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LG0RE_1RA1RF_0RC---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0RC_1RE0LF_1LE0LA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0LC_1LE0RF_1RE0RA_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_04 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB1LA_0LE0RB_0LG0LF_0RA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB1RA_0RE0LB_0RG0RF_0LA---_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RF_0LA---_1LB0LC_0LB1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LF_0RA---_1RB0RC_0RB1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD1LF_0LD1RA_0RC0RE_1LB1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD1RF_0RD1LA_0LC0LE_1RB1RG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_07 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RD_0LD1RE_1RF---_0RG0RF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LD_0RD1LE_1LF---_0LG0LF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6423_08 : ~halts (TM_from_str "1RB1LF_1LC0LD_---1LD_1LE0LD_0RF1LC_0RG0RA_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_---1RD_1RE0RD_0LF1RC_0LG0LA_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_09 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RB_---1LE_1RB0RA_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LB_---1RE_1LB0LA_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6423_10 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RE_0LD1RE_0LF---_1RG1RF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LE_0RD1LE_0RF---_1LG1LF_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_11 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1LC_0LE1RG_0RF0LC_0RA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD1RC_0RE1LG_0LF0RC_0LA---_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_12 : ~halts (TM_from_str "1RB1RC_0LC1LE_0LC1RD_0RE0RD_1LB1LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RE_0RC1LD_0LE0LD_1RB1RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_13 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LC0LD_0LD1RA_0RF0RE_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1RC0RD_0RD1LA_0LF0LE_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_14 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_15 : ~halts (TM_from_str "1RB1RD_0LB1RC_0RD0LF_0RE0RG_1LE1LA_1LF1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_0LD0RF_0LE0LG_1RE1RA_1RF1LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_16 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LE1RA_0RB---_0LC1LF_0RC0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RE1LA_0LB---_0RC1RF_0LC0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_17 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD---_0LE0RG_1LF1LD_0RB0LD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD---_0RE0LG_1RF1RD_0LB0RD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_18 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_0RF1RA_0LD0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_0LF1LA_0RD0RB_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_19 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD---_1LD1LA_1RF0LA_1RC1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD---_1RD1RA_1LF0RA_1LC1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_20 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD---_0LE1LF_1RF1RG_1LD1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD---_0RE1RF_1LF1LG_1RD1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_21 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RE_1LG0RA_1LF0RC_0LD1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LE_1RG0LA_1RF0LC_0RD1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_22 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD---_0LD1RA_1LG1LA_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD---_0RD1LA_1RG1RA_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_23 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---0LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RD1RA_0RC1RE_1LE0LF_---0RG_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6423_24 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1LE1LG_1RA1LB_1LD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---0RD_1RE1RG_1LA1RB_1RD1LG_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
