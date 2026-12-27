(* CTL7D_3658.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3658) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_00 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RE_1LB---_1RF0LG_0LB0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LE_1RB---_1LF0RG_0RB0LB_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3658_01 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RG_---0LE_1RB1LF_1LB1LC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1RD0LG_---0RE_1LB1RF_1RB1RC_0RC0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_02 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RA_1LA0RF_1LD1LC_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LA_1RA0LF_1RD1RC_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LG0RF_0LC1LC_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RG0LF_0RC1RC_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_1LF1LD_0RF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_1RF1RD_0LF0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD---_1LE0RD_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD---_1RE0LD_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RA_0LE1LE_1LA0LD_0RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD1LA_0RE1RE_1RA0RD_0LA0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3658_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RG_1LA0RA_1RC0LA_1RA---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LG_1RA0LA_1LC0RA_1LA---_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LF_1LE---_1LA0LF_1RG1LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1RF_1RE---_1RA0RF_1LG1RE_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1LE1RC_1LC0LF_0RG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LA_1RE1LC_1RC0RF_0LG0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA1RA_0LF0LA_1LD1LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA1LA_0RF0RA_1RD1RF_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RA_1LA0RF_1RC1LC_1LD0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LA_1RA0LF_1LC1RC_1RD0LF_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_12 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LF_---0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RF_---0LG_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_13 : ~halts (TM_from_str "1RB0LF_0LC---_0LF1LD_0RE0RF_1LC0LD_1RG0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0RF1RD_0LE0LF_1RC0RD_1LG0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_14 : ~halts (TM_from_str "1RB0LF_0LC---_0LG1LD_1RE1LD_0RG1LA_1RC0LE_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0RG1RD_1LE1RD_0LG1RA_1LC0RE_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_15 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RD0LC_1RE0RC_1LB1RG_0RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LD0RC_1LE0LC_1RB1LG_0LE0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_16 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RD_0LE0RG_0RC1LF_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD0LD_0RE0LG_0LC1RF_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0LG_1RB1RE_1LC0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE0RG_1LB1LE_1RC0RE_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RA1RE_0RA1LB_1LB0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LA1LE_0LA1RB_1RB0RG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_19 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_20 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA1LG_0RA0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA1RG_0LA0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_21 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LF1LD_1RE---_0RB0RD_1LA1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RF1RD_1LE---_0LB0LD_1RA1RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_22 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0LD_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0RD_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_23 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1LE0RA_1LA1LB_1LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1RE0LA_1RA1RB_1RC1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3658_24 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_1LE0RE_0LF0LF_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LG_1RE0LE_0RF0RF_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
