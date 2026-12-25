(* CTL7D_348.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 348) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LF1RD_1LE1LD_1RF0LC_0RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RF1LD_1RE1RD_1LF0RC_0LA1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_01 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_0RA---_0RF0RF_1RA0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_0LA---_0LF0LF_1LA0RB_1RF0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_1LE0RB_---0LF_0LB0LA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_1RE0LB_---0RF_0RB0RA_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_1LE0RB_---0LF_0LB0LA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_1RE0LB_---0RF_0RB0RA_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA1RF_0RB0LA_1RA1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA1LF_0LB0RA_1LA1LE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_06 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE0LD_0LC0LB_1RF0RF_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE0RD_0RC0RB_1LF0LF_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_07 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RD_1RA0LE_1RG1LF_0LC1LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LD_1LA0RE_1LG1RF_0RC1RF_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_08 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RA0LE_0LC1LE_1RA0LG_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LF_1LA0RE_0RC1RE_1LA0RG_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_09 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1LE0RC_1RF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LG_1RE0LC_1LF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_10 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1RF0LE_0LC1LE_1RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LG_1LF0RE_0RC1RE_1LF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_11 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1RF0LE_0LC1LE_1RF0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LG_1LF0RE_0RC1RE_1LF0LG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_12 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RF_1RA1LE_0RC0LC_1RG1RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD1LF_1LA1RE_0LC0RC_1LG1LC_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RE_1LE1RA_0LF0LA_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LE_1RE1LA_0RF0RA_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RA_1LE0RF_1RD1LF_1RG0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LA_1RE0LF_1LD1RF_1LG0RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_15 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RC_1RE1RA_0LF0LA_0LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LC_1LE1LA_0RF0RA_0RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_16 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RE_0LE0RG_1LF0LF_1RA0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LE_0RE0LG_1RF0RF_1LA0RA_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_17 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1LE_0LA0LD_0RG0RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LF_1RE1RE_0RA0RD_0LG0LC_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_18 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LC_1RF0LA_0LB1LA_1RG1RF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0RC_1LF0RA_0RB1RA_1LG1LF_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_19 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_0LF0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_0RF0LG_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_20 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_1RF0LA_1RC1LE_1LA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LD_1LF0RA_1LC1RE_1RA1LG_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_21 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_1RG0LE_1RF1LE_0LE0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LD_1LG0RE_1LF1RE_0RE0LC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_22 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RE_1RF0LA_0LD1LG_1RD0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LE_1LF0RA_0RD1RG_1LD0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_23 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LB0LA_0LF1LF_0RC0LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LF_0RB0RA_0RF1RF_0LC0RG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_348_24 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RG1RE_1RF0LF_0RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LF_1LG1LE_1LF0RF_0LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
