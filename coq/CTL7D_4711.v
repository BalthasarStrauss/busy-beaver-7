(* CTL7D_4711.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4711) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_00 : ~halts (TM_from_str "1RB---_0LC1LE_1LB1RD_1LC0RD_1RF1RD_1RG1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RB1LD_1RC0LD_1LF1LD_1LG1LF_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LB1LD_1LE0LF_1RE1LB_1RB0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RB1RD_1RE0RF_1LE1RB_1LB0LG_1LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4711_02 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LD1LE_0RB0RG_1RE1RA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RD1RE_0LB0LG_1LE1LA_1RG0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_0RE0LG_1LC0RF_1RE0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_0LE0RG_1RC0LF_1LE0LG_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1LA_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD1RA_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LB1LD_1LA1RG_0RG1RF_1RD0RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RB1RD_1RA1LG_0LG1LF_1LD0LD_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RB_1LB1LE_1LG0LC_0LD0RB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LB_1RB1RE_1RG0RC_0RD0LB_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4711_07 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0RD_1LE0RC_1RF0LF_1RE1LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RG0LD_1RE0LC_1LF0RF_1LE1RA_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_08 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_09 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RF0RB_0RE0LB_1LB1RE_---1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LF0LB_0LE0RB_1RB1LE_---1LG_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4711_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LE1LD_0RB1LC_1RF1LG_1RC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1RE1RD_0LB1RC_1LF1RG_1LC0LF_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LG_1RE---_1RF1LE_1LC1RA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RG_1LE---_1LF1RE_1RC1LA_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4711_12 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG1LF_0LE---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG1RF_0RE---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4711_13 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA1LF_1RC---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA1RF_1LC---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC1LD_0RA0LG_1RB0LF_0LE1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RC1RD_0LA0RG_1LB0RF_0RE1RF_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_15 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD---_1RE1LD_0LF0RG_1RG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD---_1LE1RD_0RF0LG_1LG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4711_16 : ~halts (TM_from_str "1RB0LD_1LC1LE_---0RA_1LA0LB_1LA0RF_1RE1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_---0LA_1RA0RB_1RA0LF_1LE1LG_1LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_17 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LD_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_---1RD_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1RG1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1LG1LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RC_1RG1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LC_1LG1LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_20 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1LE0LE_1RF0LD_1RG0RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD---_1RE0RE_1LF0RD_1LG0LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_21 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA1RF_0LA1LE_0LF0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA1LF_0RA1RE_0RF0RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_22 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_0RF0LA_1LA0LA_1RG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_0LF0RA_1RA0RA_1LG0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_23 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_0RF0LA_1LA0LA_1RG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_0LF0RA_1RA0RA_1LG0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4711_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1LD_1RE1LA_1LG1RA_1LA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1RD_1LE1RA_1RG1LA_1RA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
