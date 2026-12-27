(* CTL7D_5999.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5999) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_00 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RE_1RE---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LE_1LE---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_01 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1LB1LE_0LG0LD_1LB0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1RB1RE_0RG0RD_1RB0LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_02 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD0LB_1RE---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0LD0RB_1LE---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_03 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1LA_1RE---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_0LD1RA_1LE---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RA1LC_1LE1RD_1LF1LG_0RD---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_0LA1RC_1RE1LD_1RF1RG_0LD---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_05 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1LD_0RE1LF_1LF1RE_1LD1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RB1RD_0LE1RF_1RF1LE_1RD1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_06 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD---_1LE0LA_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD---_1RE0RA_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_07 : ~halts (TM_from_str "1RB0RD_0RC1RD_0RD---_1RE1RA_1LF0RF_1RG1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_0LD---_1LE1LA_1RF0LF_1LG1RG_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1LE0RF_1RF0RD_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1RE0LF_1LF0LD_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_09 : ~halts (TM_from_str "1RB0RD_1LC---_0RF1LD_1RA0LE_0RB0LG_1RG1RF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LF1RD_1LA0RE_0LB0RG_1LG1LF_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LD_1RE0LC_---0RF_1RA1RF_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_1RG1RD_1LE0RC_---0LF_1LA1LF_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE1LF_1LF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE1RF_1RF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_12 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LF1RA_1RE0LB_0RB1RD_---1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_0RF1LA_1LE0RB_0LB1LD_---1RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_13 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LG1LD_1RE0LC_---0RF_1RA1RF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RG1RD_1LE0RC_---0LF_1LA1LF_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RB1LD_1LE0LC_1RC1LG_1RA1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LB1RD_1RE0RC_1LC1RG_1LA1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_15 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LC_1LF1LE_0LF0LA_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RC_1RF1RE_0RF0RA_0LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5999_16 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RA1LD_0LC1LC_1RG1RF_0LD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1LA1RD_0RC1RC_1LG1LF_0RD0LC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_17 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_0RB0LE_1LD1LC_1RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RF1RD_0LB0RE_1RD1RC_1LG0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5999_18 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RF1LD_1RA0LE_0LF0LG_1RD---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_0LF1RD_1LA0RE_0RF0RG_1LD---_0RD0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_19 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_0RF0RG_1LF0RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_0LF0LG_1RF0LD_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_20 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RB_1LE1RA_0LF0LE_0RB0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LB_1RE1LA_0RF0RE_0LB0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_21 : ~halts (TM_from_str "1RB0RE_1LC---_0RE1RD_1LF1RE_0RB1RD_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LE1LD_1RF1LE_0LB1LD_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_22 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LE0LD_1RA1LE_0RA1LF_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RE0RD_1LA1RE_0LA1RF_0RC0RG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_23 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1LD_1LB0LD_1LF0RB_0RA---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1RD_1RB0RD_1RF0LB_0LA---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5999_24 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LG0LD_0RA0LC_1RA1LF_0LB---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0RG0RD_0LA0RC_1LA1RF_0RB---_0LD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
