(* CTL7D_5836.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5836) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_00 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LD0LB_1LE1LF_1RF0RE_0LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RD0RB_1RE1RF_1LF0LE_0RG1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_01 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF1LD_1RD0RE_0RB1RE_---1LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF1RD_1LD0LE_0LB1LE_---1RB_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RF1LD_1LA1LG_---0LD_0RA1RF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LF1RD_1RA1RG_---0RD_0LA1LF_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_03 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RA_1RF0LB_1LG0RE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LA_1LF0RB_1RG0LE_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_04 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RE_1RF0LD_1LG0RE_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LE_1LF0RD_1RG0LE_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD0RB_1LE1LG_1LC1LF_0LF1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD0LB_1RE1RG_1RC1RF_0RF1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RF_1LE---_1LF0LG_1RA0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LF_1RE---_1RF0RG_1LA0LB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD0LD_1LA1LE_0RF0LA_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_0LD0RD_1RA1RE_0LF0RA_0LG1LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_08 : ~halts (TM_from_str "1RB1LC_1LC---_1LG1RD_1LE0RD_1LF0RB_0LE0LA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1RG1LD_1RE0LD_1RF0LB_0RE0RA_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_09 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LA0RC_---1LE_1RF0LB_1RG1RF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RA0LC_---1RE_1LF0RB_1LG1LF_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_10 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_1LA0LG_---0LD_1LC0RA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RE_1RA0RG_---0RD_1RC0LA_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_11 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LB0LD_1LE1LD_0RF1RG_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RB0RD_1RE1RD_0LF1LG_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_12 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1RE_1RA0RA_---0LF_0RB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1LE_1LA0LA_---0RF_0LB1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_13 : ~halts (TM_from_str "1RB1LD_0LC1RA_0LB1RD_1LC0RE_0RF0RG_1LD---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LA_0RB1LD_1RC0LE_0LF0LG_1RD---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_14 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1LG_0RE0LF_1RF1RE_1LC0LA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1RG_0LE0RF_1LF1LE_1RC0RA_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_15 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RF_1LE0RE_---0LA_1RG0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD1LF_1RE0LE_---0RA_1LG0RB_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_16 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_1LF0LA_---0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1RB1LC_1RC1RE_1RF0RA_---0LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_17 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RC1LA_1RF0LE_1RA0LC_1LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LC1RA_1LF0RE_1LA0RC_1RG1RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_18 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA0LD_1LE0RG_0RF0LC_---1RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA0RD_1RE0LG_0LF0RC_---1LG_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RE_1LB1LA_---0RF_1RG0LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LE_1RB1RA_---0LF_1LG0RA_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_20 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RB_1RC1LE_0LF1LG_0RF0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LB_1LC1RE_0RF1RG_0LF0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_21 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA---_1RG0LE_1LF1LE_1RF0LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA---_1LG0RE_1RF1RE_1LF0RB_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_22 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0RC1LE_0LF0LA_0RB---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0LC1RE_0RF0RA_0LB---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RB1LE_1LA0LF_0RD0LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD---_0LB1RE_1RA0RF_0LD0RA_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5836_24 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RC1RE_0LB0LE_---0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LC1LE_0RB0RE_---0RG_1LD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
