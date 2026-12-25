(* CTL7D_1027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD0LF_1RA0RB_---1LF_1RD0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD0RF_1LA0LB_---1RF_1LD0RG_0RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_01 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_1LA1LG_0LF1LC_1LB1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LA_1RA1RG_0RF1RC_1RB1RF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD1RG_1RE1LD_1LB1RF_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD1LG_1LE1RD_1RB1LF_1LA0RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_1RE0LE_1RF0RG_1LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_1LE0RE_1LF0LG_1RB1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1LE---_1LG1LF_0RB1LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LA_1RE---_1RG1RF_0LB1RC_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD0LA_1LE1LA_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD0RA_1RE1RA_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1LD_1LD0LG_0LA0RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RA1RD_1RD0RG_0RA0LD_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA0RF_1RC0LA_0LE0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RA0LF_1LC0RA_0RE0RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_1LA0RE_1RF0LA_1RB0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LG_1RA0LE_1LF0RA_1LB0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA1RG_0RD1LC_0LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA1LG_0LD1RC_0RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD---_1LE0LE_1RF0LD_0RG0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD---_1RE0RE_1LF0RD_0LG0LA_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LF1RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RF1LB_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RD_1RC0LA_0LF0RA_0LB1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD1LD_1LC0RA_0RF0LA_0RB1RF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1LA---_1RF0LA_1LE1LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_1RA---_1LF0RA_1RE1RE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_15 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LD1RD_1LA1RF_1RA1LA_1RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1RD1LD_1RA1LF_1LA1RA_1LG0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_16 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LC0RD_1LE1RF_1LA0LA_1RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RC0LD_1RE1LF_1RA0RA_1LG1LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_17 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_18 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LE0RA_0LF1LF_1RD1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1RE0LA_0RF1RF_1LD1LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE0RD_0RA1RC_1LA0LF_1LC1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE0LD_0LA1LC_1RA0RF_1RC1RG_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_21 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RF1LD_1RD1LE_0RG0LC_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LF1RD_1LD1RE_0LG0RC_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_1LE1RD_1RD1LC_---0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF1RA_1RE1LD_1LD1RC_---0RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RB1LD_1RE0LC_0RF0LE_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LB1RD_1LE0RC_0LF0RE_1LA---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1027_24 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RF1RD_---1LA_1LB0LD_1LB0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LF1LD_---1RA_1RB0RD_1RB0LG_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
