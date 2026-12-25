(* CTL7D_381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RG_1LA0LE_1RA1LF_1RB0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0LG_1RA0RE_1LA1RF_1LB0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_1LB1RE_0RA1LC_---1LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LG_1RB1LE_0LA1RC_---1RE_1RE0LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_1LA0LE_0LG0LD_0LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LA_1RA0RE_0RG0RD_0RC0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RB_1LA1LE_1RD1LD_0RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LB_1RA1RE_1LD1RD_0LG1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_1LF1LE_1LD---_1LA1LC_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LB_1RF1RE_1RD---_1RA1RC_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RG_1LE---_1LG0LF_1RG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0LG_1RE---_1RG0RF_1LG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RF_1LA0LA_0RG0RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LF_1RA0RA_0LG0LE_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_07 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0LC_1RE1RF_1LC1LE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD0RC_1LE1LF_1RC1RE_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LE1RA_0LF0RE_1LA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD0LG_1RE1LA_0RF0LE_1RA0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_09 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_0RG1RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_0LG1LA_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_10 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_11 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_0RG1LA_1RF0LD_0LG1LC_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_0LG1RA_1LF0RD_0RG1RC_1RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_12 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_1RF1LA_1RD0LD_1LC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_1LF1RA_1LD0RD_1RC0RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_13 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LA_1LE1LA_1LF0LC_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1RA_1RE1RA_1RF0RC_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1LC_1RB1LF_1RG1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1LE1RC_1LB1RF_1LG1RA_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_15 : ~halts (TM_from_str "1RB0LE_0LC1LD_1LA1LC_1LG0RE_0RF1RE_1RA0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_1RA1RC_1RG0LE_0LF1LE_1LA0RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_16 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_1RB1LF_0LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_1LB1RF_0RG0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_17 : ~halts (TM_from_str "1RB0LE_0LC1LF_---1LD_1RE0RF_0LF1LE_0RA1LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_---1RD_1LE0LF_0RF1RE_0LA1RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_18 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD1LC_0RE0RC_1RF1LG_1LE---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1LD1RC_0LE0LC_1LF1RG_1RE---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_19 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RD1LC_---1RA_1LF1LE_1RG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LD1RC_---1LA_1RF1RE_1LG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_20 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RD1RC_1LE---_1LA0LA_1LF0RG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LD1LC_1RE---_1RA0RA_1RF0LG_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_21 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LD1LC_1LE0RE_1RB1LA_1RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RD1RC_1RE0LE_1LB1RA_1LG1LD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_22 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_1LA1LB_1LF1LG_0LA1LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LF_1RA1RB_1RF1RG_0RA1RF_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_23 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LG_1RE1LG_1RF0LF_1RC1LA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RG_1LE1RG_1LF0RF_1LC1RA_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_381_24 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0LD_1LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LF_1LF0RD_1RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
