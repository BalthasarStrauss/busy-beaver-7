(* CTL7D_6635.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6635) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LE0LA_0RB1LF_0LG1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RE0RA_0LB1RF_0RG1RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0RE1LF_0LB1RC_0RA1LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0LE1RF_0RB1LC_0LA1RG_0RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_02 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD0LD_1LE0LE_0RF0LD_0RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD0RD_1RE0RE_0LF0RD_0LG1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6635_03 : ~halts (TM_from_str "1RB1RA_1RC1LE_0LD0RA_1LF0LE_0LD1LD_0RC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_0RD0LA_1RF0RE_0RD1RD_0LC0RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_1LB1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_1RB1RD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_05 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_---0RB_1LF0RG_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_---0LB_1RF0LG_1RA0RF_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_06 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_---1LE_1LA0LB_1RG0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_---1RE_1RA0RB_1LG0LG_1LA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_07 : ~halts (TM_from_str "1RB1RC_1LC---_1LG1RD_0RA1RE_1LF0RC_0RC0LF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RG1LD_0LA1LE_1RF0LC_0LC0RF_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6635_08 : ~halts (TM_from_str "1RB1RC_1LC1LD_0LF0LD_1LE0RA_0LB0RB_1LG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0RF0RD_1RE0LA_0RB0LB_1RG1LG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_09 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_1LE1RG_1LC1RA_0RD0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RF0LD_1RE1LG_1RC1LA_0LD0RF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_10 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD1RF_1LE0LE_0LA0LC_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD1LF_1RE0RE_0RA0RC_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_---0RA_1LE0LE_1LG1LF_1LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_---0LA_1RE0RE_1RG1RF_1RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6635_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD0LC_1LB0RF_1RG0LB_1RE---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD0RC_1RB0LF_1LG0RB_1LE---_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_13 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA1LE_1LC0RF_0LD1LA_---0RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA1RE_1RC0LF_0RD1RA_---0LG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_14 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LB_1RA1LD_0RG1RF_1LF1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RB_1LA1RD_0LG1LF_1RF1RC_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_15 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1LE0RB_1RA0LA_0RA0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_1RE0LB_1LA0RA_0LA0LG_1LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6635_16 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RD0LB_0RE1RE_1LB0RA_0RB0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LD0RB_0LE1LE_1RB0LA_0LB0LG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6635_17 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA1RD_0RA1LE_1RC0LB_0RD---_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA1LD_0LA1RE_1LC0RB_0LD---_0RE1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_18 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1LD_1RE0RA_1LC1LF_0LE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1RD_1LE0LA_1RC1RF_0RE1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_19 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA0RD_1RE0LF_1LD1RA_0LA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA0LD_1LE0RF_1RD1LA_0RA0RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6635_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1LB_0LE1RD_1RC0LB_0RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1RB_0RE1LD_1LC0RB_0LA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
