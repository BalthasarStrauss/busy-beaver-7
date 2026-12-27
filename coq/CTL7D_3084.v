(* CTL7D_3084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3084) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_01 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LA1RD_0RB1LE_---0LF_1RA0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_0RA1LD_0LB1RE_---0RF_1LA0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_02 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RE0LD_0LC1LD_1LF---_1RA1RC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_0LE0RD_0RC1RD_1RF---_1LA1LC_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RB---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LB---_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_0LF1RG_1RA---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_0RF1LG_1LA---_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RF_0LB0LE_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LF_0RB0RE_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_---0LD_1RE0LE_1RF0LB_0LA1LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_---0RD_1LE0RE_1LF0RB_0RA1RA_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LE1LB_1LF0LA_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1RE1RB_1RF0RA_1RG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LC0LF_1RA0RC_1LD1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RC0RF_1LA0LC_1RD1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA0LD_1LE0LE_0RB0LB_1LA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA0RD_1RE0RE_0LB0RB_1RA---_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1LE0LD_0LF0LB_1RF0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1RE0RD_0RF0RB_1LF0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LB1RA_1RA1LF_0LA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RB1LA_1LA1RF_0RA1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LF_0RE1LC_1LB1RA_0LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RF_0LE1RC_1RB1LA_0RB0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LC1RB_1LB1LF_0LB0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RE_1RC1LB_1RB1RF_0RB0RC_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_14 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD1RD_0LE0RF_1RA1LF_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD1LD_0RE0LF_1LA1RF_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_15 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RE0LC_1RA0RA_1RE---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_1LE0RC_1LA0LA_1LE---_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_16 : ~halts (TM_from_str "1RB0RG_1RC1LA_0LD---_1LE1LD_1LF1RE_1LA0LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RA_0RD---_1RE1RD_1RF1LE_1RA0RD_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_17 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1RA_1LE1RF_1LB1LE_---0LB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD1LA_1RE1LF_1RB1RE_---0RB_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_18 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0LA0LE_0LA0RF_0LC1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_0RA0RE_0RA0LF_0RC1LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_19 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LF_0RE1RG_1LF0RB_0RF0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0RF_0LE1LG_1RF0LB_0LF0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_20 : ~halts (TM_from_str "1RB1LA_0LC0LB_1LE1RD_1RC0RF_1RF0LA_---0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1RE1LD_1LC0LF_1LF0RA_---0LG_1RE1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_21 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RF_1LF1LE_1LB1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LF_1RF1RE_1RB1LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_22 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LB0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RB0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RB_1LE1LF_---1LF_0LA0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LB_1RE1RF_---1RF_0RA0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3084_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_---0LB_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_---0RB_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
