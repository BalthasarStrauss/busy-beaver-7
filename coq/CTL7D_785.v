(* CTL7D_785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_00 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RD1LB_1RE0RC_1LF1RD_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1LD1RB_1LE0LC_1RF1LD_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_01 : ~halts (TM_from_str "1RB0LE_0LC1LD_0LF0RD_1LE---_1RF0RB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_0RF0LD_1RE---_1LF0LB_0LG1RA_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_02 : ~halts (TM_from_str "1RB0LE_0LC1LF_0LD1LC_0RE1LG_1RB0LC_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_0RD1RC_0LE1RG_1LB0RC_0LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_0RB1LC_1LA0RF_0LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE0LD_0LB1RC_1RA0LF_0RB0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RA_1LE0LF_1RF1LE_0RG0LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LA_1RE0RF_1LF1RE_0LG0RD_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD---_1LE0RG_1LD1LF_0LB1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD---_1RE0LG_1RD1RF_0RB1RE_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RA_1LA---_1LF0RG_0LC0LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LA_1RA---_1RF0LG_0RC0RG_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LE0LE_1RF0LD_0RG0RA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD---_1RE0RE_1LF0RD_0LG0LA_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LE0LE_1RF0LD_0RG1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD---_1RE0RE_1LF0RD_0LG1RG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LD_1LE0LG_1LF0RA_0LB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RD_1RE0RG_1RF0LA_0RB1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RF_1LA1RC_1RF0LE_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD1LF_1RA1LC_1LF0RE_1RG---_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LD_0RA1LF_0LD0RD_1LE1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RD_0LA1RF_0RD0LD_1RE1RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_0RD0LC_1RE1LB_0RF1LG_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0LD0RC_1LE1RB_0LF1RG_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0RF_1RA1LE_1RC1LF_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0LF_1LA1RE_1LC1RF_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_15 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_1RA0LE_0LD0RF_1RC---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LG_1LA0RE_0RD0LF_1LC---_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RG_0RE0LD_1LD1LF_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LG_0LE0RD_1RD1RF_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_17 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RB_1LE1LG_1RB1LF_0LD0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LB_1RE1RG_1LB1RF_0RD0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA1LB_1LA0LA_1LD0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA1RB_1RA0RA_1RD0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LE0LG_0RA1LD_1RE0RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RE0RG_0LA1RD_1LE0LA_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_0LA1LF_1LD0RD_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_0RA1RF_1RD0LD_1RC1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_22 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0RD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0LD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_23 : ~halts (TM_from_str "1RB0LE_1LC---_1LE1RD_0RC1LA_1RF0LD_0LC1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RE1LD_0LC1RA_1LF0RD_0RC1RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_785_24 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG1LF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG1RF_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
