(* CTL7D_5521.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5521) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA1RA_1LA0LF_0RC0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA1LA_1RA0RF_0LC0LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RG_0LA0RB_1LA1LD_---0RD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LG_0RA0LB_1RA1RD_---0LD_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0LG_---0LF_1LG1LD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0RG_---0RF_1RG1RD_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RB_1LA1LB_1LF1LF_1LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LB_1RA1RB_1RF1RF_1RG0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_04 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_1LB1LG_0RA1LC_1LE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LF_1RB1RG_0LA1RC_1RE1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_05 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LE_1LB0LF_1RF1LC_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RE_1RB0RF_1LF1RC_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_06 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LF_0LE0RA_0RA1LC_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RF_0RE0LA_0LA1RC_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RA_1LA---_0RB0LF_0LG1LD_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LA_1RA---_0LB0RF_0RG1RD_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5521_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_0LE---_0LG1LF_0LD1LB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LB_0RE---_0RG1RF_0RD1RB_1RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LA0LE_0LD0RA_0RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RA0RE_0RD0LA_0LG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD---_0RB0LG_1RF1RG_1LA0LB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD---_0LB0RG_1LF1LG_1RA0RB_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5521_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RF_1LE1RE_1RD0LA_0RB---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD1LF_1RE1LE_1LD0RA_0LB---_1RG0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RC_1LE1LA_1RD0LF_0RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LC_1RE1RA_1LD0RF_0LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LB_1RE1LF_1LD1RA_1LG1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RB_1LE1RF_1RD1LA_1RG1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_16 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0RE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_0LE1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_17 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_0LF0LC_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RD_0LE1RF_0RF0RC_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_18 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RG0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_---1RD_0LA0RG_0RF1RB_1LG0LG_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_19 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_0RF0LE_0LA0LC_0RG0LD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_0LF0RE_0RA0RC_0LG0RD_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_20 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_0RF0LE_0LA0LC_1RC0RD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_0LF0RE_0RA0RC_1LC0LD_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5521_21 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RF_1LB1RA_0RC1LA_0RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LF_1RB1LA_0LC1RA_0LG---_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_22 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RF_1LB1LE_1RA0RB_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1LF_1RB1RE_1LA0LB_1LA0LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_23 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_---0LA_0LF1LF_0RF0LB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1LA_---0RA_0RF1RF_0LF0RB_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5521_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RA_---1LA_0LB1LF_0LC1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LA_---1RA_0RB1RF_0RC1RG_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
