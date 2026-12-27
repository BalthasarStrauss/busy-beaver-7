(* CTL7D_5988.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5988) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_00 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1LG_0RE---_1LF0RF_0LC0RD_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1RG_0LE---_1RF0LF_0RC0LD_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0RD1LE_1LF1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0LD1RE_1RF1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1LE1LF_0LF0LE_0RB0RG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1RE1RF_0RF0RE_0LB0LG_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_03 : ~halts (TM_from_str "1RB1RC_1LA---_1LD0RC_1LE1LF_1LC0LA_0RG0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RD0LC_1RE1RF_1RC0RA_0LG0RF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_1LE1RG_1LF0LE_0RB0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_---1LD_1RE1LG_1RF0RE_0LB0RG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE0LD_0RC1LD_0LF1RA_---1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1LE0RD_0LC1RD_0RF1LA_---1RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_06 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0RC1LE_0LF1LD_0RA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0LC1RE_0RF1RD_0LA1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LF0LD_1LE---_0LC0RF_1LG1RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RF0RD_1RE---_0RC0LF_1RG1LG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LC_0RB0LF_1RA1RE_---0LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RC_0LB0RF_1LA1LE_---0RG_0LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_09 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RC_1LE0RE_0LC0RF_1LG0RA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LC_1RE0LE_0RC0LF_1RG0LA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_10 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RC_1LF1LE_1RE0RA_0LD0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LC_1RF1RE_1LE0LA_0RD0RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_11 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0LG_0RE0LD_1LF0RB_0LC---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0RG_0LE0RD_1RF0LB_0RC---_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_12 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_13 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LD1LC_1LA1RF_---1RD_1RA0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1RD1RC_1RA1LF_---1LD_1LA0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_14 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RG1LD_1RA0LE_---1LF_0LG0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LG1RD_1LA0RE_---1RF_0RG0LG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_15 : ~halts (TM_from_str "1RB1RD_0RC1LF_0RD---_1RE0RA_1LB0LG_1RG0LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_0LD---_1LE0LA_1RB0RG_1LG0RD_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_16 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1RA_0RE0RD_0RC1LB_0LG1LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF1LA_0LE0LD_0LC1RB_0RG1RA_1RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_17 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LD1RC_1LE0RA_0RG0LF_0LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RD1LC_1RE0LA_0LG0RF_0RB---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_18 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LC1RA_0RB0RD_0RF1LD_1LG1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RC1LA_0LB0LD_0LF1RD_1RG1RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_19 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LE1RA_1RC1LF_0RD0LE_0RG0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RE1LA_1LC1RF_0LD0RE_0LG0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_20 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RB_0LF1RE_1LC---_1LG1RA_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD0LB_0RF1LE_1RC---_1RG1LA_0LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_21 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1LF_0LE1LA_0LD1RA_1LG---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD1RF_0RE1RA_0RD1LA_1RG---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RD0RA_0RG1RF_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LD0LA_0LG1LF_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LB1LC_1LD1RA_0RE0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RB1RC_1RD1LA_0LE0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5988_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LE0RD_1RG1RE_1LF0RA_0RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RE0LD_1LG1LE_1RF0LA_0LG0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
