(* CTL7D_2057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2057) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LC_1RE0LE_1LA---_1RB1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1RC_1LE0RE_1RA---_1LB1LG_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_0RE1LE_1LF1RG_1LD1LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_0LE1RE_1RF1LG_1RD1RA_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LE_1RE0LB_1LF0RA_1RE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0RE_1LE0RB_1RF0LA_1LE0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_04 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD---_1RE1RE_1RB1RF_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD---_1LE1LE_1LB1LF_1RG0LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_05 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1LE0RC_0RG1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RC_1RE0LC_0LG1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_06 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_07 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LA0LD_1RE1LD_0RC0RF_1LC1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RA0RD_1LE1RD_0LC0LF_1RC1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD---_1RE0LF_1LF0RA_0LD1LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD---_1LE0RF_1RF0LA_0RD1RD_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD0RF_1LE0LA_1LE1LC_0LB1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD0LF_1RE0RA_1RE1RC_0RB1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1RE1RA_1RF0RD_1LD0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1LE1LA_1LF0LD_1RD0LA_0RA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD---_1LE1RF_1LG1LF_0LA1RA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD---_1RE1LF_1RG1RF_0RA1LA_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LF_1RE1RF_1RF---_1LG1RA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD1RF_1LE1LF_1LF---_1RG1LA_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1RF1LD_0LA1LF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1LF1RD_0RA1RF_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_14 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD1RF_1LD0LE_1LB0LA_0RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD1LF_1RD0RE_1RB0RA_0LA---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_15 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1RE_1LE1RB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1LE_1RE1LB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_16 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1LD_0LE---_1LA1LE_1RE0RA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1RD_0RE---_1RA1RE_1LE0LA_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_17 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RA_0RB1RE_---0RF_0LD1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1LA_0LB1LE_---0LF_0RD1LC_0LA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2057_18 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LE1LD_1LB---_0RF0RG_1RA0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_0RE1RD_1RB---_0LF0LG_1LA0LG_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_19 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0LD_1LE0LE_1RB0LA_1RB0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0RD_1RE0RE_1LB0RA_1LB0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_20 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RC1LA_1RE1LC_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LC1RA_1LE1RC_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA1RC_1RB0RF_1RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA1LC_1LB0LF_1LA---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE1LD_1LA---_0RA0RF_0LA0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE1RD_1RA---_0LA0LF_0RA0LC_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2057_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE1LD_1LA1LD_1RB0RF_0LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE1RD_1RA1RD_1LB0LF_0RC1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2057_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LD_1RE---_1LF1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RD_1LE---_1RF1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
