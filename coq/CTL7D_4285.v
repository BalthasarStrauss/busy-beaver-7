(* CTL7D_4285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_00 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD1LC_1LE0LA_1RF0LA_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1RD1RC_1RE0RA_1LF0RA_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LB_1RA---_0RG1LA_0RE1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RB_1LA---_0LG1RA_0LE1RF_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE---_1LF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1LE---_1RF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RA_0LA---_0LF0LC_1LG0LC_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LA_0RA---_0RF0RC_1RG0RC_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1RA0LF_1LG1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1LA0RF_1RG1RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_1LA0LA_0LD0RA_0LA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LD_1RA0RA_0RD0LA_0RA0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_06 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_1LA1LD_0LD0LG_0RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_1RA1RD_0RD0RG_0LC1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LB1RD_1RE0RD_0LB0LG_1RF1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RB1LD_1LE0LD_0RB0RG_1LF1RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LF_1LA1LF_0LD0LG_0RA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RF_1RA1RF_0RD0RG_0LA1RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LD0LF_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RD0RF_1RG0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_10 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LD_0LF1LG_0LD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LB_1RA1RD_0RF1RG_0RD1RD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_11 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LF_0LF1LG_0LD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LB_1RA1RF_0RF1RG_0RD1RD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0LA_1LA1LA_1RF0LD_0LC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0RA_1RA1RA_1LF0RD_0RC0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_13 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD1LC_1RA---_1RF0RF_1RG1LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1RD1RC_1LA---_1LF0LF_1LG1RF_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4285_14 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RG1LD_1RE1LB_---0RF_0LD1RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LG1RD_1LE1RB_---0LF_0RD1LG_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_15 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LF1LG_---0LC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RF1RG_---0RC_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_16 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_0LA1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_0RA1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_17 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_1RE1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_1LE1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_18 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LG0LD_1LE---_0LF1LF_0LC0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RG0RD_1RE---_0RF1RF_0RC0LG_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_19 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LC_1LA1RA_1RF1RD_---0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RC_1RA1LA_1LF1LD_---0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_20 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1LF_0LE0RG_---1LC_0LC1RE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD1RF_0RE0LG_---1RC_0RC1LE_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_21 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RA_1LA0RA_0LG0LF_1LC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LA_1RA0LA_0RG0RF_1RC1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_22 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LE_1LA1RB_0LF0LA_1LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1LD0RE_1RA1LB_0RF0RA_1RA0RG_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_23 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LA_1RG1RA_1RF0LC_1LC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RA_1LG1LA_1LF0RC_1RC1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4285_24 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LA1LD_1RD0LD_1RB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LG_1RA1RD_1LD0RD_1LB0LE_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
