(* CTL7D_5851.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5851) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0RC1LG_1LB1RC_0LA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LE_0LC1RG_1RB1LC_0RA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_1RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_1LD---_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_02 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_0RF0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_1RG0RF_0LF0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_03 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RE1RD_0LD1RC_0RF0RG_1LD---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LE1LD_0RD1LC_0LF0LG_1RD---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_04 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF0RE_0RB0RE_1LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF0LE_0LB0LE_1RG1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LC1LD_0LE0LD_0RF1LG_0RA---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RC1RD_0RE0RD_0LF1RG_0LA---_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD1LA_0RF1LE_1LD0LE_1RG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LD1RA_0LF1RE_1RD0RE_1LG0LF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_07 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_1RD1LE_0LF0LC_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LA1RD_1LD1RE_0RF0RC_1LG1RG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RD0LB_1LF0RE_0LD1RA_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LD0RB_1RF0LE_0RD1LA_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_0LF1LE_---0LD_0RG1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_0RF1RE_---0RD_0LG1RF_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_10 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0LD_0LE0RA_1LG1LF_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1LD0RD_0RE0LA_1RG1RF_0RG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_11 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB1RE_1RC1LC_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB1LE_1LC1RC_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5851_12 : ~halts (TM_from_str "1RB0RC_0LA1RB_1RD1RF_1LE1LD_0RA0LD_1RG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LB_1LD1LF_1RE1RD_0LA0RD_1LG1LA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_13 : ~halts (TM_from_str "1RB0RC_0LC1RF_0RA1LD_0LE---_1LA0LF_1LG0RB_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_0LA1RD_0RE---_1RA0RF_1RG0LB_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LD1RC_0RA1LE_0LB1LF_0LE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RD1LC_0LA1RE_0RB1RF_0RE0RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_15 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RF_1LE1RB_1LA1LC_1RG0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LF_1RE1LB_1RA1RC_1LG0LB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_16 : ~halts (TM_from_str "1RB0RC_0RC1LF_0RD1RC_1LE1RC_0LB0LE_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_0LD1LC_1RE1LC_0RB0RE_0RE0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_17 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD1LA_0RE1RE_1LC1RD_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1RD1RA_0LE1LE_1RC1LD_1RG0RB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_18 : ~halts (TM_from_str "1RB0RC_1LB1RC_1RD1LC_0RA1RE_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_1LD1RC_0LA1LE_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_19 : ~halts (TM_from_str "1RB0RC_1LC---_0RE1RD_1LF1RC_1RD0RA_1LC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LE1LD_1RF1LC_1LD0LA_1RC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LC_0RE1LF_0RB1RB_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RC_0LE1RF_0LB1LB_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1RD_1RB1LD_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0LD1LD_1LB1RD_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_22 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD1RE_0LA1RA_1LB1RF_---1RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RG_1RD1LE_0RA1LA_1RB1LF_---1LB_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_23 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LE1RD_0RC1RC_1LF0RG_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0RE1LD_0LC1LC_1RF0LG_1RA0RF_1RE---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5851_24 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RF1LD_1RA0LE_1LB---_0RA0LG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RF_0LF1RD_1LA0RE_1RB---_0LA0RG_0RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
