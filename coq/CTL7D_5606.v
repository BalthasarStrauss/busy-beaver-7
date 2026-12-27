(* CTL7D_5606.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_1RC0RD_1LF1LC_0LB0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RE1LD_1LC0LD_1RF1RC_0RB0RG_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_01 : ~halts (TM_from_str "1RB---_0LC1LE_1LF1LD_1LA0LE_0RG1LF_1LE0LC_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RF1RD_1RA0RE_0LG1RF_1RE0RC_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_02 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1RC1LD_0RA0LF_0LG0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1LC1RD_0LA0RF_0RG0RE_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_03 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1LB_1RE1RG_1LF1LG_---0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LA1RB_1LE1LG_1RF1RG_---0RE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RC_0RE1LB_0LA1LF_0LG0LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LC_0LE1RB_0RA1RF_0RG0RC_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_06 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RA_1LB0RC_0LG1LF_0LE0RD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LA_1RB0LC_0RG1RF_0RE0LD_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_07 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LG_1LE0LA_1LD1RF_0RB0LE_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RG_1RE0RA_1RD1LF_0LB0RE_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LG_1LD1LE_0LE1RA_0RB0RG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1RG_1RD1RE_0RE1LA_0LB0LG_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LF_0RB1RF_1LG1LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LA_1RE0RF_0LB1LF_1RG1RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0RB_0LE0RA_1LF1LA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0LB_0RE0LA_1RF1RA_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5606_11 : ~halts (TM_from_str "1RB---_0RC1LC_1LA1RD_1RA0LE_0LD1LF_0RG1LG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA1LD_1LA0RE_0RD1RF_0LG1RG_0LD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RE_1LE1RD_0RG0LF_1RC0LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LE_1RE1LD_0LG0RF_1LC0RE_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_13 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RB_0LA0LF_0LG0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0LD1LD_1RE1LB_0RA0RF_0RG0RD_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1LE0RD_1RF0LG_1RB0RF_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RA0RD_1RE0LD_1LF0RG_1LB0LF_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_15 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_1RE1LG_0RF1RE_0LA0RE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RD_1LE1RG_0LF1LE_0RA0LE_1RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_16 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1RE0LG_0RE1LA_0LC1LE_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF0RD_1LE0RG_0LE1RA_0RC1RE_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_17 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LA_1LF0RB_1LF1RB_0LB0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1RA_1RF0LB_1RF1LB_0RB0RG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0RE1RD_1LF1RA_0RC0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0LE1LD_1RF1LA_0LC0RE_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_19 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE0LC_0RF1LD_0RB0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE0RC_0LF1RD_0LB0RG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RA1LD_0LC0RE_1LB1RF_1RG0RE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LA1RD_0RC0LE_1RB1LF_1LG0LE_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_1LA1LE_1LG0LC_0LE0RB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF1RD_1RA1RE_1RG0RC_0RE0LB_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0RG_1LF0RB_0RD0LD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG1RD_1RE0LG_1RF0LB_0LD0RD_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_23 : ~halts (TM_from_str "1RB---_1LC1RF_1LF1LD_1LE0LB_0RB0LC_0RG1RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RF1RD_1RE0RB_0LB0RC_0LG1LE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5606_24 : ~halts (TM_from_str "1RB---_1RC0LA_1RD0LB_0RE0RB_0LF0LE_1LG0RF_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1LD0RB_0LE0LB_0RF0RE_1RG0LF_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
