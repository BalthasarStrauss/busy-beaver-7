(* CTL7D_339.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 339) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_0LA0RG_1LA1LD_1LG---_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LD_0RA0LG_1RA1RD_1RG---_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_1LA1LG_1LC---_0RG0LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RC_1RA1RG_1RC---_0LG0RB_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LE0RA_1LG1LF_1RD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LD_1RE0LA_1RG1RF_1LD1RA_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0LD_0RF1LE_0LC1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LG_0RA0RD_0LF1RE_0RC1LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LE1RG_0LB1LE_0LA0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_0RE1LG_0RB1RE_0RA0LG_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE1RG_0LB1LE_0LA0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1LE1LG_0RB1RE_0RA0LG_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LD_1LA1RB_1LC1RE_0RG---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0RD_1RA1LB_1RC1LE_0LG---_0LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA0LC_1RF1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RE_0RC---_1RA0RC_1LF1LG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RE_1LA0RD_0LF0LE_1RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LE_1RA0LD_0RF0RE_1LG1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RE_0LA0RD_0RF0LA_1LD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD1LE_0RA0LD_0LF0RA_1RD0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RE_0LA0RD_0RF0RC_1LD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD1LE_0RA0LD_0LF0LC_1RD0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD0LA_1LE1RA_1LF0LC_1LB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD0RA_1RE1LA_1RF0RC_1RB0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD0LA_1LE1RA_1LF0LC_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD0RA_1RE1LA_1RF0RC_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC1RD_1LD1LA_1RF0LA_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RC1LD_1RD1RA_1LF0RA_1LB0LA_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_15 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RA_1LA---_0LF0LA_0RA0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LA_1RA---_0RF0RA_0LA0RD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_16 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RA_1LA---_0LF0LE_0RA0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LA_1RA---_0RF0RE_0LA0RD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_17 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RE_1LA---_0LF0LE_0RA0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LE_1RA---_0RF0RE_0LA0RD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_18 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_1LE1RC_1LF0LA_0RD1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LA_1RE1LC_1RF0RA_0LD1RD_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RC_1LA1RF_1LB0LA_---1RA_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LC_1RA1LF_1RB0RA_---1LA_0LD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA---_1RF0LA_0LF1RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LE_0RA---_1LF0RA_0RF1LA_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_21 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA---_1RF0LA_1RB0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LE_0RA---_1LF0RA_1LB0RC_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_22 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_23 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_339_24 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RG_0LE---_1LA1LF_1LE0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LG_0RE---_1RA1RF_1RE0RC_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
