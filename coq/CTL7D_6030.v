(* CTL7D_6030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_00 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE1RD_1RC0LE_1RF1LE_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE1LD_1LC0RE_1LF1RE_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LE0RD_1RD1LA_1LF---_0RG0LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RE0LD_1LD1RA_1RF---_0LG0RA_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_1RC1LD_---1RA_0RE1LF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LE_1LC1RD_---1LA_0LE1RF_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_0RE---_1RG1LF_0LA0LF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LA_0LE---_1LG1RF_0RA0RF_0LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RB_0LF0LC_1RA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LB_0RF0RC_1LA---_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RB_1LF1LC_1RB---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LB_1RF1RC_1LB---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RF_1LA0LC_---1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LF_1RA0RC_---1RG_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE1LA_1RF0LC_0RF0RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE1RA_1LF0RC_0LF0LA_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LA---_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_1RE1RF_0RC1LB_1LF0LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB0RG_1LA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LB0RF_1LB0LG_1RA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LC0LD_0RD1LE_1RB0LA_1RE1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RC0RD_0LD1RE_1LB0RA_1LE1LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE1RD_1LA0RB_---0LF_1LD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE1LD_1RA0LB_---0RF_1RD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF1RD_0RF0RE_1LB0RD_1RE1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF1LD_0LF0LE_1RB0LD_1LE1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0LD_1RE1LE_0LB---_1LA0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RF0RD_1LE1RE_0RB---_1RA0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_16 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LF_---1LE_1RF1LE_1LC1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RF_---1RE_1LF1RE_1RC1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_17 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1LF_0LE---_1RF1LE_1LC1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1RF_0RE---_1LF1RE_1RC1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RA_0RB1LE_1LD1RF_---0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LA_0LB1RE_1RD1LF_---0LG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_19 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD1RA_1LB1RE_1RD1LF_---0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD1LA_1RB1LE_1LD1RF_---0RA_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6030_20 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_0RE1LE_0LA0RD_---1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_0LE1RE_0RA0LD_---1LA_0RA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_21 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_1LE1LD_1LB1RE_---1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_1RE1RD_1RB1LE_---1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LB_1RG0LE_0RG1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RB_1LG0RE_0LG1RF_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1RE1LE_1LF0LD_1LG0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---0RD_1LE1RE_1RF0RD_1RG0RE_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6030_24 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RF0LD_1LE---_1RF1LA_1LB0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0LF0RD_1RE---_1LF1RA_1RB0LG_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
