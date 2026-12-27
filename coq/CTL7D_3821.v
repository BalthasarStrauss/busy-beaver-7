(* CTL7D_3821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_01 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE0LD_1RE0LA_1RA0RC_1LG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE0RD_1LE0RA_1LA0LC_1RG0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_02 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RF1RD_1LE1LD_0LB1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LF1LD_1RE1RD_0RB1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE1LA_0LG0LB_---1RF_1RE0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1LE1RA_0RG0RB_---1LF_1LE0LG_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0RD_0RG1RE_1LA1LC_1LG0LD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_---0LD_0LG1LE_1RA1RC_1RG0RD_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_---1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_---1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_06 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0RD_1RB1RC_1LA1LC_0LG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0LD_1LB1LC_1RA1RC_0RG---_0RD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_07 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0LB_1LB1RE_0LG0LC_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0RB_1RB1LE_0RG0RC_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0RE_1LB1RE_0LG0LC_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0LE_1RB1LE_0RG0RC_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1LA0RC_0RA1RB_1LG0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1RA0LC_0LA1LB_1RG0RC_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LE1RD_0LD0RB_0LF0LC_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RE1LD_0RD0LB_0RF0RC_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_11 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RC_1LB0RE_0LA0RE_---0LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LC_1RB0LE_0RA0LE_---0RG_1LG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_12 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RA_0LE0RA_1LF---_1LG0LD_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1LA_0RE0LA_1RF---_1RG0RD_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_13 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD---_1RE0LB_1RF0RA_1LG0LB_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD---_1LE0RB_1LF0LA_1RG0RB_0LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LA0LD_1RC0RG_0LD1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_1RA0RD_1LC0LG_0RD1RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_0RB0LE_1LB1RF_0LD---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LG_0LB0RE_1RB1LF_0RD---_0LA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE0RG_1LF1LF_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE0LG_1RF1RF_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_---0LE_1RB1LA_1LG0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_---0RE_1LB1RA_1RG0RD_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_18 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0LG_0LE0LA_1LA0LC_---0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0RG_0RE0RA_1RA0RC_---0RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LC_1RF0LE_0LD0LB_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RC_1LF0RE_0RD0RB_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LE1RC_1RF1LE_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RE1LC_1LF1RE_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD0RA_0LE0LD_1RF1LE_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD0LA_0RE0RD_1LF1RE_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RE_0RE1RG_1LF0RF_0LA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LE_0LE1LG_1RF0LF_0RA1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3821_24 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0LA_---0RE_0LB1RF_0LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0RA_---0LE_0RB1LF_0RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
