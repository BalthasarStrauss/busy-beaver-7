(* CTL7D_1684.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1684) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_1LG1LE_1RF0LF_0RA0RC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_1RG1RE_1LF0RF_0LA0LC_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_01 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RE_0LE1LD_1RA1LF_0RG0LF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LE_0RE1RD_1LA1RF_0LG0RF_0RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF0LC_1LE0LB_1LA1RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RF0RC_1RE0RB_1RA1LD_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_04 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_05 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_06 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RF_1RE0RA_1LF0LB_1RG0LE_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1LF_1LE0LA_1RF0RB_1LG0RE_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_07 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_08 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RF_1RE0RB_1LF0RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD1LF_1LE0LB_1RF0LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_09 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RG_1LE1RD_1LF0LE_1LA0RD_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LG_1RE1LD_1RF0RE_1RA0LD_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_10 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RA_0LE0LD_1RD0LF_1RG0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LA_0RE0RD_1LD0RF_1LG0LA_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_0LE0LD_0RB1LF_1LA1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LC_0RE0RD_0LB1RF_1RA1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1684_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RB_1LE0RB_0LA0LF_0LE0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LB_1RE0LB_0RA0RF_0RE0RG_1RF0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_13 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LG_1RE1RD_1LF0RA_1LD0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD1RG_1LE1LD_1RF0LA_1RD0RF_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_14 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RG1RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LG1LA_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_15 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1RE0RC_1LF1RG_1LC0LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RF_1LE0LC_1RF1LG_1RC0RC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_16 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RB0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LB0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_17 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_1LA0LC_0LF1RF_0RC1RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_1RA0RC_0RF1LF_0LC1LG_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_18 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_1LA0LC_0RB1RF_0RC1RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_1RA0RC_0LB1LF_0LC1LG_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_19 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB0RE_1RG0LF_0LE1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LB_1RB0LE_1LG0RF_0RE1RE_0LA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_20 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1LD_1LE0LF_1RG0LD_0RB1LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD1RD_1RE0RF_1LG0RD_0LB1RE_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_21 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RG_1RE1LD_1RA0LB_0LF0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LG_1LE1RD_1LA0RB_0RF0RE_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LD_1RE0LC_0LD1LB_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RD_1LE0RC_0RD1RB_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LF_1LA1LE_1LG0LA_1LC0RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RF_1RA1RE_1RG0RA_1RC0LD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1684_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LF_1RE0LE_1RA1RB_1LC1LF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RF_1LE0RE_1LA1LB_1RC1RF_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
