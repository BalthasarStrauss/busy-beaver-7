(* CTL7D_1633.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1633) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LA0LB_1LF0RG_1LA1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0LD---_1RA0RB_1RF0LG_1RA1RD_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC1LA_1LA0LG_1LE0RF_1RB0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RC1RA_1RA0RG_1RE0LF_1LB0LC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1RG1LE_1LA1RA_1RG0RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA---_1LG1RE_1RA1LA_1LG0LA_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_0LG1LE_0LA0LF_1RG---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_0RG1RE_0RA0RF_1LG---_0LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RA_1LA0LE_1LD1LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LA_1RA0RE_1RD1RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0LB_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0RB_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_1LA0LE_1LD1LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LA_1RA0RE_1RD1RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RA_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LA_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_0LF1LB_1LD0RA_0RA1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LE_0RF1RB_1RD0LA_0LA1LE_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RA0LA_1RF1RA_1RB0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LA0RA_1LF1LA_1LB0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_10 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_11 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RD0RC_1LA0LD_1LD0RF_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1LD0LC_1RA0RD_1RD0LF_1LE0LG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1LC_1LD1LF_1RG1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1LE1RC_1RD1RF_1LG1RA_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_13 : ~halts (TM_from_str "1RB0LE_0LC1LA_---0RD_1LE1RD_1LF1LB_0LG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_---0LD_1RE1LD_1RF1RB_0RG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_14 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RD1LA_0RE1LF_1LB0RA_0LG0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LD1RA_0LE1RF_1RB0LA_0RG0RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_15 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_16 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1RA1LG_---0LC_0RD1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1LA1RG_---0RC_0LD1LF_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_17 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0LC_1LE0LF_1RF0RD_1LC1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD0RC_1RE0RF_1LF0LD_1RC1LG_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1633_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_1LE1RF_0LF1RF_0RB0LA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LG_1RE1LF_0RF1LF_0LB0RA_1RC1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1LE1RD_1LG1LF_0LA1LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1RE1LD_1RG1RF_0RA1RA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_20 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD---_1LE0RB_0LF1LD_0LA1RG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD---_1RE0LB_0RF1RD_0RA1LG_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_21 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1LC_1LE0RC_1LB1LE_1LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1RC_1RE0LC_1RB1RE_1RE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1633_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LG_1LE0LD_1LA0LF_0LG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1RG_1RE0RD_1RA0RF_0RG---_0RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1LF_1RD1RE_1LA0LF_0LG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1RF_1LD1LE_1RA0RF_0RG1RE_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1633_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE1RB_1LA0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RA_1RE1LB_1RA0RF_1RC0RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
