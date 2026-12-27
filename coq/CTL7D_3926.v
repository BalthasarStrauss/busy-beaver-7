(* CTL7D_3926.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3926) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_00 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_---0LA_1LF0RA_0RD1LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_---0RA_1RF0LA_0LD1RA_0LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3926_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0LA_0RB1LD_1RF1LC_---1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0RA_0LB1RD_1LF1RC_---1LG_1LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_1LB1LA_1RF0LD_1RG0LF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_1RB1RA_1LF0RD_1LG0RF_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_03 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RF_1LB0RG_0LA1LC_0RA1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1LD0LF_1RB0LG_0RA1RC_0LA1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0LG0RA_0LF0LC_1LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0RG0LA_0RF0RC_1RA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_05 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RD_1LD1RA_0RB0LA_0RC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LD_1RD1LA_0LB0RA_0LC1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RC_1RF1LE_1LD0LA_0RG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LC_1LF1RE_1RD0RA_0LG0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_---1LA_1LF0LD_0RF0LA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LA_---1RA_1RF0RD_0LF0RA_1LG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_09 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_10 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1LD_0LE0LA_0RF0LE_1LA1LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_---1RD_0RE0RA_0LF0RE_1RA1RC_1RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1LC_0RE0LA_---0RA_1RE0LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1RC_0LE0RA_---0LA_1LE0RC_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_12 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LB_0RE0LA_1LE1RA_1LD0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RB_0LE0RA_1RE1LA_1RD0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3926_13 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RD_1RE0LA_1LA0RD_1LG1LB_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LD_1LE0RA_1RA0LD_1RG1RB_1RD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_14 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---1RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---1LG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_15 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RF_0RG1LE_1RF1LA_1RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RA1LF_0LG1RE_1LF1RA_1LG1LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3926_16 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RA_1RE---_1LA1LG_1RG0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LA_1LE---_1RA1RG_1LG0RA_0RA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_17 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LE_0LE0RB_1LG1RF_1LA---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1RE_0RE0LB_1RG1LF_1RA---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_18 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RA_0LE---_0RF1LF_1RG0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LA_0RE---_0LF1RF_1LG0RA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3926_19 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RB_1LE1LG_0LA0LD_1RC---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RD1LB_1RE1RG_0RA0RD_1LC---_0RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_20 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA0LB_1RD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA0RB_1LD0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_21 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LD0RF_1LE0LE_0LA0LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1RD0LF_1RE0RE_0RA0RD_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_22 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD0RB_1LD1LE_0LA1LG_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD0LB_1RD1RE_0RA1RG_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_23 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE0RG_1RC0RF_1LA0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RA_0LE0LG_1LC0LF_1RA0RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3926_24 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
