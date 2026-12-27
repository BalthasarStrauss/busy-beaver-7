(* CTL7D_5683.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5683) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_00 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LB_1RE1RC_1LC1LA_1LG1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RB_1LE1LC_1RC1RA_1RG1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_01 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RG0LD_1LE0LD_0RF1LC_0LB0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_1LG0RD_1RE0RD_0LF1RC_0RB0LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1RC0LE_0LB1LF_1RE1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LA1LD_1LC0RE_0RB1RF_1LE1RG_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_03 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RA1LD_1RE0LB_---0RF_1LB1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LA1RD_1LE0RB_---0LF_1RB1LA_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE0LA_1LC0LE_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA0RD_0RE0RA_1RC0RE_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA1LD_0LE0LB_1RF0LD_1RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA1RD_0RE0RB_1LF0RD_1LG---_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_06 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LE1LD_1RC1RD_---0LF_0RA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_1RE1RD_1LC1LD_---0RF_0LA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_07 : ~halts (TM_from_str "1RB0RD_0RC0RB_0RD1LG_1RE---_1LF1LE_0LC1LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_0LD1RG_1LE---_1RF1RE_0RC1RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_08 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1LG_1LE0RG_0LD1LF_0LA---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1RG_1RE0LG_0RD1RF_0RA---_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LE0RD_0RB0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RE0LD_0LB0LG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LC1RA_0RE0RD_0RB0RF_0LD---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0RC1LA_0LE0LD_0LB0LF_0RD---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LB1RA_0RE0RG_1LF---_0LF1RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RB1LA_0LE0LG_1RF---_0RF1LA_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE0LD_1LF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE0RD_1RF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_13 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LF1LD_1RE---_1LF0RE_1LB0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RF1RD_1LE---_1RF0LE_1RB0RG_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RA0LB_1RE0LA_0RF1RE_0LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LA0RB_1LE0RA_0LF1LE_0RC1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_15 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RA_0RA0LE_1LF0LD_0LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LA_0LA0RE_1RF0RD_0RC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_16 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LD1RE_1RC0RB_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RD1LE_1LC0LB_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_17 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA1RA_---1RE_1LF0LF_0RG1LE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA1LA_---1LE_1RF0RF_0LG1RE_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_18 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LB1RD_0LB1RC_1RF0LF_0LA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RB1LD_0RB1LC_1LF0RF_0RA1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_19 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD---_1RE0RG_1RA0LF_0LD1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD---_1LE0LG_1LA0RF_0RD1RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_20 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD1RA_1RE0LB_0LF1RD_---1LD_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0RD1LA_1LE0RB_0RF1LD_---1RD_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_21 : ~halts (TM_from_str "1RB0RE_1LC---_0LC1RD_1RF0RE_1LD0RF_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RC1LD_1LF0LE_1RD0LF_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_22 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LE0RB_1LF1LG_1RD0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RE0LB_1RF1RG_1LD0LD_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_23 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0RB1LF_1LB1RA_0LG---_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_0LB1RF_1RB1LA_0RG---_1LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5683_24 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_0LF1RA_1LD0LA_0RB0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LF_0RF1LA_1RD0RA_0LB0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
