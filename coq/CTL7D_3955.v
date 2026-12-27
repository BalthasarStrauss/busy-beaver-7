(* CTL7D_3955.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3955) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3955_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA1LD_0LB---_0LC1RF_0RG1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA1RD_0RB---_0RC1LF_0LG1RG_0LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3955_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RG0LD_0LE0LA_1LA0LF_1RA---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LG0RD_0RE0RA_1RA0RF_1LA---_1LC0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_---0RD_0LE1LD_1RF0LF_1RG0LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_---0LD_0RE1RD_1LF0RF_1LG0RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1RA_0LE---_0LF0LE_1RF1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1LA_0RE---_0RF0RE_1LF1RG_1LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_04 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LB0LG_0RF0RE_0LG0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0RD_1RB0RG_0LF0LE_0RG0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RG1RD_1RB0LE_0LF1LF_1LC1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LG1LD_1LB0RE_0RF1RF_1RC1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_06 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_0LF0LB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_0RF0RB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_07 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE0LD_0LB1LD_0RG1RF_0RA1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE0RD_0RB1RD_0LG1LF_0LA1LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3955_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF1RD_---1LE_1LB0LE_0RA0RB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RF1LD_---1RE_1RB0RE_0LA0LB_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_09 : ~halts (TM_from_str "1RB0RC_1RC0RD_1RD---_1LE1RA_0LG0LF_1LE0LE_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1LD---_1RE1LA_0RG0RF_1RE0RE_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_10 : ~halts (TM_from_str "1RB0RC_1RC0RD_1RD0LC_0RE1LF_0LF1RA_1LC1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1LD0RC_0LE1RF_0RF1LA_1RC1RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_11 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_1LA0LE_1LB1LE_1RA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_1RA0RE_1RB1RE_1LA0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_12 : ~halts (TM_from_str "1RB0RD_0LC0RA_---1LD_1LE1RF_1RB0LE_0RG1RD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_---1RD_1RE1LF_1LB0RE_0LG1LD_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_13 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_0RE0LD_0LF0RE_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_0LE0RD_0RF0LE_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3955_14 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LC1LD_0RE1LE_0LA1RF_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LG_0RC1RD_0LE1RE_0RA1LF_1LA0RF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_15 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1LC_0LE0LC_1LA0RG_1LE---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD1RC_0RE0RC_1RA0LG_1RE---_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_16 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LA1LD_1RA0LE_0RC0LF_1LB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_1RA1RD_1LA0RE_0LC0RF_1RB1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_17 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD0RA_0LE0LF_1LA1LC_0LG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1LD0LA_0RE0RF_1RA1RC_0RG1RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_18 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0LD_1RE1RA_1LF0LC_1RC1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0RD_1LE1LA_1RF0RC_1LC1RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_19 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RC_1LA0LE_0RC1LB_1LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD1LC_1RA0RE_0LC1RB_1RG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_20 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD0LE_1LC1RA_0RF0LC_1LD---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_1LD0RE_1RC1LA_0LF0RC_1RD---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_21 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_22 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_1LE1RF_0LA1RA_0RD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1LD0RF_1RE1LF_0RA1LA_0LD1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_23 : ~halts (TM_from_str "1RB0RD_1LC---_0RE1LD_1LE0LC_1RF0LG_1LC1RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LE1RD_1RE0RC_1LF0RG_1RC1LA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3955_24 : ~halts (TM_from_str "1RB0RD_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
