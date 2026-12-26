(* CTL7D_1382.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1382) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_00 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG1RD_---0RE_1LF1RF_0LG0RE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG1LD_---0LE_1RF1LF_0RG0LE_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE0RB_1RF1LG_1RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE0LB_1LF1RG_1LA0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_02 : ~halts (TM_from_str "1RB0LB_1RC---_1RD1LE_1LC0RG_1RC1LF_0RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1LD1RE_1RC0LG_1LC1RF_0LA0RC_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_03 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RE_1LB1RF_0RF1RB_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LE_1RB1LF_0LF1LB_0RF1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_04 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LF_1RE---_0RF0RD_1LG1RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RF_1LE---_0LF0LD_1RG1LB_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_05 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LG_1LA1RE_0RC1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD1RG_1RA1LE_0LC1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_06 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LC0LD_1RF1LE_1LF1LB_0RA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RC0RD_1LF1RE_1RF1RB_0LA0LD_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_07 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1RF_0RE---_1LE0LA_1RG1LG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD1LF_0LE---_1RE0RA_1LG1RG_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_08 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD1LE_1RF0LC_1LA1LB_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD1RE_1LF0RC_1RA1RB_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_09 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0LE_1LA0RE_1LC---_1RG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD0RE_1RA0LE_1RC---_1LG0RE_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_10 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1LC_1LE0LA_0RF---_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1RC_1RE0RA_0LF---_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_11 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD---_0RG1RE_1LA1RF_1RD0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD---_0LG1LE_1RA1LF_1LD0RG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_12 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_0LF0LA_1RE0RF_1RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_0RF0RA_1LE0LF_1LD0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1LF_1LB1RF_1LA0LA_0RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1RF_1RB1LF_1RA0RA_0LG0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_14 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RE_1RA1LE_1RA1RF_0RG0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LE_1LA1RE_1LA1LF_0LG0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_15 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LD0RG_1LE1LD_0RF1LF_---0LA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RD0LG_1RE1RD_0LF1RF_---0RA_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_16 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_1LE1RA_1RG0LF_1RE0LE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1LD---_1RE1LA_1LG0RF_1LE0RE_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_17 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RA1LC_1RF0RB_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LA1RC_1LF0LB_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_18 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0RD_1RE0LE_1LF1RG_---0LB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RG_1LD0LD_1LE0RE_1RF1LG_---0RB_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_19 : ~halts (TM_from_str "1RB0LC_0LC---_1LE0LD_0RC1LG_1RF1LE_1LD0RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RE0RD_0LC1RG_1LF1RE_1RD0LE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_20 : ~halts (TM_from_str "1RB0LC_0LC0LD_0RD1LA_1RF1LE_0LD1LG_0RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RD_0LD1RA_1LF1RE_0RD1RG_0LA0LE_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_21 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LE0LD_1RE1LG_0RF1LC_0RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1RE0RD_1LE1RG_0LF1RC_0LB1LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_22 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RA1LD_0LE1LG_1LA1LF_1LA1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1LA1RD_0RE1RG_1RA1RF_1RA1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_23 : ~halts (TM_from_str "1RB0LC_0LC0RG_---1RD_1RE1LF_1LD1RB_0LA0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_---1LD_1LE1RF_1RD1LB_0RA0RD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1382_24 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1LG_0LE---_1LG0RF_1RE1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1LD1RG_0RE---_1RG0LF_1LE1LA_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
