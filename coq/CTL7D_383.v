(* CTL7D_383.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 383) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0LA_1RE1RG_0RF0LB_0LG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_0LD0RA_1LE1LG_0LF0RB_0RG---_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RB_0RE0RB_1LF1RG_0LA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LB_0LE0LB_1RF1LG_0RA0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_383_02 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RB_1LB0RB_0LF0LD_1LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LB_1RB0LB_0RF0RD_1RC1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_0RE0RB_1LF1LA_0LA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LG_0LE0LB_1RF1RA_0RA0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_04 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_1LB0LA_0RA1LF_1LC0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1LA_1RB0RA_0LA1RF_1RC0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_06 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_1LE0RF_1RG0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LG_1RE0LF_1LG0RF_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_07 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD---_1LA1LF_0RD1RF_0RG0LD_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD---_1RA1RF_0LD1LF_0LG0RD_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RG_0LA---_1LF0RD_0LG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LG_0RA---_1RF0LD_0RG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD---_1LE1RD_0LG1LF_1LA1LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD---_1RE1LD_0RG1RF_1RA1RA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RA_0RE0RA_1LF0RG_0LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LA_0LE0LA_1RF0LG_0RA0RF_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1RE0RB_1RF0LG_1LG1RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA---_1LE0LB_1LF0RG_1RG1LA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LE1RF_1RA1LA_1RE0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RE1LF_1LA1RA_1LE0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LE1RF_1RA1LA_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RE1LF_1LA1RA_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LF1LD_0LA1RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RF1RD_0RA1LG_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_15 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LG1LF_1LE0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RG1RF_1RE0LG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_16 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LD0RE_1LA1LE_1LG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0LG_1RD0LE_1RA1RE_1RG0LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RA_0RF0LA_0LD0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA0LA_0LF0RA_0RD0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_383_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RA_1LE0RB_1LF0LD_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LA_1RE0LB_1RF0RD_0RA1RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LE0RB_1LA0LE_0RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LG_1RE0LB_1RA0RE_0LG---_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC0RD_1LA1RD_0RF0LA_1LD---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RC0LD_1RA1LD_0LF0RA_1RD---_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_21 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LC_0RE1RA_1RF1LG_1LC---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RC_0LE1LA_1LF1RG_1RC---_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_22 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1LD_0RA0LA_1LC0RF_1RE1RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1RD_0LA0RA_1RC0LF_1LE1LG_1LE1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_23 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG---_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_383_24 : ~halts (TM_from_str "1RB0LE_1LC---_1LG1RD_0RF1LA_1RD0LD_1LC0RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG1LD_0LF1RA_1LD0RD_1RC0LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
