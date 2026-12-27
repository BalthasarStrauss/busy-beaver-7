(* CTL7D_5909.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5909) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RF1LD_1LE0LC_0LB0LG_0RD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LF1RD_1RE0RC_0RB0RG_0LD1LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_01 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RD_1RA0LE_0RB0LF_0RF1LG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LD_1LA0RE_0LB0RF_0LF1RG_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_02 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_0RE0RC_1LF0RG_0LA0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LE_0LE0LC_1RF0LG_0RA0RF_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0RB_1LE1RB_1LF0LG_0RB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0LB_1RE1LB_1RF0RG_0LB0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RC_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LC_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_0RE0RG_1RB0LF_0RB1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1LD_0LE0LG_1LB0RF_0LB1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD1LF_1LE---_1LA0RE_1LG0LA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1LD1RF_1RE---_1RA0LE_1RG0RA_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LD_0LA0LE_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE0RD_0RA0RE_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA1LD_0RE0RA_1RC1RF_0RC---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RA1RD_0LE0LA_1LC1LF_0LC---_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1LE1LD_0RF0LF_0LA0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1LE_1RE1RD_0LF0RF_0RA0LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LE1LA_---0RB_1LF1LG_1LG1RD_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RE1RA_---0LB_1RF1RG_1RG1LD_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_11 : ~halts (TM_from_str "1RB0LD_0LC1RD_1RE1LA_0RE0LA_1RF---_1RG0LC_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1LE1RA_0LE0RA_1LF---_1LG0RC_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_12 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RB_1LE0LF_0LF0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1LB_1RE0RF_0RF0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_13 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1LA_0LE1LE_1LF0LE_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1RA_0RE1RE_1RF0RE_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_14 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_1LE0RF_0RB0LF_1RG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_1RE0LF_0LB0RF_1LG0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_15 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RD_1LE1RB_0LG0LF_---0RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LD_1RE1LB_0RG0RF_---0LD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_16 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RC0RD_1LG0RE_1LF1RE_1LB0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1LC0LD_1RG0LE_1RF1LE_1RB0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_17 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RC0RA_0RE---_0RF0LA_1LG1RF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_1LC0LA_0LE---_0LF0RA_1RG1LF_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RA_1LG0LE_0RB1LA_1LA---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LA_1RG0RE_0LB1RA_1RA---_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_19 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG0LD_1RE1LE_1LB0LA_0RC1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG0RD_1LE1RE_1RB0RA_0LC1LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_20 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE1RD_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE1LD_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_21 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LA1RC_0RD1RE_1LB0RF_1LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1RA1LC_0LD1LE_1RB0LF_1RG0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_22 : ~halts (TM_from_str "1RB0LD_1LC1LG_---0LD_0RE0LB_1LD0RF_1RE1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_---0RD_0LE0RB_1RD0LF_1LE1LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_23 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0RA1LE_0LG1LC_1RD0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0RF1RA_0LA1RE_0RG1RC_1LD0LD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5909_24 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LC1LA_---1RE_0RF0LG_0RB0RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RC1RA_---1LE_0LF0RG_0LB0LE_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
