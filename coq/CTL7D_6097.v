(* CTL7D_6097.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6097) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_00 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RB_1LA---_0LD0LF_0LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD1LB_1RA---_0RD0RF_0RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG0LD_0LE0LC_0RF1LD_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG0RD_0RE0RC_0LF1RD_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_0RC1LG_0LC---_1RG1RA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LA0RD_0LC1RG_0RC---_1LG1LA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF0LA_0LB0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF0RA_0RB0RC_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_05 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LD_0RE0LC_1LF0RA_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RD0RD_0LE0RC_1RF0LA_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC1LA_1LF0RB_---1LD_0RG0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC1RA_1RF0LB_---1RD_0LG0RD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LA_0RF0RE_1LB0RD_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1RA_0LF0LE_1RB0LD_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6097_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LE---_1LG0LA_1LF0LA_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0LF_1RE---_1RG0RA_1RF0RA_1RA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0RB1LA_0LB1LG_1RD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_0LB1RA_0RB1RG_1LD0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6097_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RG_1RA1LD_1RD0LE_1RB0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LG_1LA1RD_1LD0RE_1LB0LB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_0LE0LF_0RB1LD_0RA1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_0RE0RF_0LB1RD_0LA1RA_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_12 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RE_0LA0LB_1LG0RF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LE_0RA0RB_1RG0LF_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_13 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE0RD_1RC1RF_0RE0RA_0LB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RD_1RE0LD_1LC1LF_0LE0LA_0RB1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RC_1LE0LF_1LD0RC_1LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1LC_1RE0RF_1RD0LC_1RA0LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_15 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RG_1RE0LC_1LG1RF_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LG_1LE0RC_1RG1LF_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_16 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RE_1RE0LE_1LA1RE_1LC0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0LE_1LE0RE_1RA1LE_1RC0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_17 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE0RD_---1RE_1LA1RG_1LC0LF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE0LD_---1LE_1RA1LG_1RC0RF_1LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_18 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LD0RC_1RE0LA_1LB1RC_1LB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RD0LC_1LE0RA_1RB1LC_1RB0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_19 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LF1RB_1LE0RB_---0LD_0RG1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RF1LB_1RE0LB_---0RD_0LG1RD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_20 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RE_1LF0RE_0RF1RE_1LD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0LE_1RF0LE_0LF1LE_1RD1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_21 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD1LG_0LD1LE_1RF1RE_0RC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD1RG_0RD1RE_1LF1LE_0LC0LF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_22 : ~halts (TM_from_str "1RB1LG_0LC---_1RE0RD_0RE1RA_1LF0RC_1RE0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LE0LD_0LE1LA_1RF0LC_1LE0RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_23 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0RD_0RE0LA_1LB1RF_1RB---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0LD_0LE0RA_1RB1LF_1LB---_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6097_24 : ~halts (TM_from_str "1RB1LG_0RC1LA_0RD1LF_1LE---_0RC0RG_0LF1RA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_0LD1RF_1RE---_0LC0LG_0RF1LA_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
