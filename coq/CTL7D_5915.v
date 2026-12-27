(* CTL7D_5915.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5915) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_00 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD---_1RE0LA_1LF0LG_0RA0LE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD---_1LE0RA_1RF0RG_0LA0RE_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_01 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LA_1LA1LE_1LC1LA_---0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RA_1RA1RE_1RC1RA_---0RG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_02 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD---_1LA0LE_0RF0LD_1RG1LA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD---_1RA0RE_0LF0RD_1LG1RA_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_03 : ~halts (TM_from_str "1RB0RB_0LC1RD_---1LD_0LE0LF_1LF1RA_1RE1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_---1RD_0RE0RF_1RF1LA_1LE1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_04 : ~halts (TM_from_str "1RB0RB_0RC---_0LD0LF_0RE1LC_1LD1RE_0LA1LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_0RD0RF_0LE1RC_1RD1LE_0RA1RG_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_05 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LF_1LE1RD_0LA1LC_0LA1LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1LD0RF_1RE1LD_0RA1RC_0RA1RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_06 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_1RG1LB_0LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_1RD1LC_1RE1RF_1LG1RB_0RA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_07 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RC_1LE1LF_---0RF_0LA1LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1LC_1RE1RF_---0LF_0RA1RG_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_08 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LB1RD_1LE1RC_0LC0LF_0LA0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RB1LD_1RE1LC_0RC0RF_0RA0LE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_09 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD---_0LD1RA_0RB0RF_1LF1RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD---_0RD1LA_0LB0LF_1RF1LG_0RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_10 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1LG_1LA0LC_1LF1RE_---1LD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD1RG_1RA0RC_1RF1LE_---1RD_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_1LG1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LB0RB_1RG1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_12 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_0LA0LF_0RD1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RB1LD_1RE1LC_0RA0RF_0LD1RB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LF_0RB1LC_1LG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RF_0LB1RC_1RG0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_14 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD1RB_0LE---_0RA0LF_1LE1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LC_1RD1LB_0RE---_0LA0RF_1RE1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5915_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LG0LD_1LE0LD_1LF1LG_1LA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1RG0RD_1RE0RD_1RF1RG_1RA1RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_16 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA0LB_0LF1RE_1RD1RE_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RA0RB_0RF1LE_1LD1LE_0RG0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_17 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1LD_1LE0LF_1RA0RA_1LD1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_---1RD_1RE0RF_1LA0LA_1RD1RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_18 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RA_1LB0LE_0LA0LD_0LG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LA_1RB0RE_0RA0RD_0RG1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_19 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1LC_0LC1RE_---1RA_1LF1RG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1RC_0RC1LE_---1LA_1RF1LG_0LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5915_20 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RF_1LE1LD_0RA0LD_1RG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1LF_1RE1RD_0LA0RD_1LG1LA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_21 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LG_1LE---_0RB1LG_1LD1RA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RG_1RE---_0LB1RG_1RD1LA_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_22 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1LD_1LA1RG_1RC0LF_0RE1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LE_1LD1RD_1RA1LG_1LC0RF_0LE1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5915_23 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RG1LD_1RE0LF_1LD1RD_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LG1RD_1LE0RF_1RD1LD_1LA0RF_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5915_24 : ~halts (TM_from_str "1RB0RC_0LC1RD_0RG1LA_1LE1RC_0RA0LF_0LE0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LD_0LG1RA_1RE1LC_0LA0RF_0RE0RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
