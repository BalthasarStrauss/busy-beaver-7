(* CTL7D_1240.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1240) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_00 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RG_1RA0LE_1LC0LC_0RD1RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LG_1LA0RE_1RC0RC_0LD1LF_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_01 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RE_0LF1LC_0LD0LE_1RF0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LE_0RF1RC_0RD0RE_1LF0LG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LC_0RE0RF_1LF1RD_0LG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RC_0LE0LF_1RF1LD_0RG0LA_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_03 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LC_1RE1RB_0LA0RC_1LG0LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RC_1LE1LB_0RA0LC_1RG0RF_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_04 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LE_0LE0RF_0LF0LA_1RG0LC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RE_0RE0LF_0RF0RA_1LG0RC_1RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_05 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC0RG_1LC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC0LG_1RC0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC0RG_1LC0LA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC0LG_1RC0RA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_07 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC1RB_0LG0LA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC1LB_0RG0RA_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_08 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC1RB_0RG0LA_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC1LB_0LG0RA_0RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_09 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RG_1LC1RB_1LC0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LG_1RC1LB_1RC0RA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RG_0LE1LD_1LF0LD_0RC0LA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LG_0RE1RD_1RF0RD_0LC0RA_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RG_1LE0RF_0RC1RA_1LD0LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LG_1RE0LF_0LC1LA_1RD0RF_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_12 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD1LG_0LE1LD_1RA---_1LF0LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0RD1RG_0RE1RD_1LA---_1RF0RD_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1240_13 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD---_0RE1RG_1LE0RF_1RG1LA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD---_0LE1LG_1RE0LF_1LG1RA_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RD_1LE0RF_1RB1LG_0LE1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LD_1RE0LF_1LB1RG_0RE1RF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1240_15 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RG_1LE1RC_0LA1RA_0RE0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LG_1RE1LC_0RA1LA_0LE0RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_16 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LB_0LE0RG_0RF1LE_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RB_0RE0LG_0LF1RE_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_17 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LB_1LE0RC_1RC1LE_0LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RB_1RE0LC_1LC1RE_0RD0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_18 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LB_1LE0RC_1RC1LE_1LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RB_1RE0LC_1LC1RE_1RD0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_19 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD0RG_1LE1LD_0LF1RB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD0LG_1RE1RD_0RF1LB_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_20 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_21 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_0RE0LD_1RF1RG_1LA1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_0LE0RD_1LF1LG_1RA1RG_0LB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_22 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_0RE1RF_1LC1RG_1LA1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_0LE1LF_1RC1LG_1RA1RG_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_23 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_0RE1RF_1RF1RG_1LA1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_0LE1LF_1LF1LG_1RA1RG_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1240_24 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_1LE1RD_1LB1LA_0RB0LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_1RE1LD_1RB1RA_0LB0RG_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
