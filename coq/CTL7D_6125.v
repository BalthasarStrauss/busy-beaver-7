(* CTL7D_6125.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6125) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6125_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LD_0RE1LA_1RF---_0RA1RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LA0RD_0LE1RA_1LF---_0LA1LB_1LE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_1LA---_0RF0RE_1RG0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_1RA---_0LF0LE_1LG0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_02 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE1RE_0RB1LF_1LA0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE1LE_0LB1RF_1RA0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_03 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_0RA1LE_0LF1LG_1RD0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0LA_0LA1RE_0RF1RG_1LD0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_04 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6125_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LD1RG_1RF1LE_1LD0LB_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RD1LG_1LF1RE_1RD0RB_1LA0LF_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_06 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RA_1LF1LE_0RA0LD_1LG0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LA_1RF1RE_0LA0RD_1RG0LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_07 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LF1RD_1LE---_1LG1LF_1RG0LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RF1LD_1RE---_1RG1RF_1LG0RE_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD1LF_1LE---_0LE1RA_1LF0RB_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0LD1RF_1RE---_0RE1LA_1RF0LB_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LA1LD_0RE0LC_---1RA_1RA1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RA1RD_0LE0RC_---1LA_1LA1LG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LG_1RA1LB_1LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1RG_1LA1RB_1RE1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE0LF_1RB1LB_0RD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE0RF_1LB1RB_0LD1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_---0LD_1LE0LG_1RA0RE_1RE0LB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_---0RD_1RE0RG_1LA0LE_1LE0RB_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LF1RE_1LE0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RF1LE_1RE0LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_1LE0RA_1RA1LF_0LD1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0RF_1RE0LA_1LA1RF_0RD1RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6125_15 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LB_1LE---_0RB0LF_1LF1LA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RB_1RE---_0LB0RF_1RF1RA_1RE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_16 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LD0LE_1LA0LD_0LG1RA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RD0RE_1RA0RD_0RG1LA_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_17 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RB_---0LE_1LG1LF_1LE0LD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LB_---0RE_1RG1RF_1RE0RD_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_18 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RE0LD_1LE0LC_0RF1LG_1LD0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0LE0RD_1RE0RC_0LF1RG_1RD0LA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_19 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1LF_1LE---_0LE1RA_1RG0RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1RF_1RE---_0RE1LA_1LG0LB_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_20 : ~halts (TM_from_str "1RB1LB_0RC0RG_0RD1LC_1LE1LF_0LE1RA_1LB---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0LD1RC_1RE1RF_0RE1LA_1RB---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_21 : ~halts (TM_from_str "1RB1LB_0RC1LA_1LB0RD_0RE1RG_1LF0LA_0LE---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_1RB0LD_0LE1LG_1RF0RA_0RE---_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA1LF_1RB0RF_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA1RF_1LB0LF_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6125_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA1LF_1RB1RF_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA1RF_1LB1LF_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6125_24 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1LA_1LE0RF_0LD1RB_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1RA_1RE0LF_0RD1LB_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
