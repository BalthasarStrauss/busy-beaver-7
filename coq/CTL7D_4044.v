(* CTL7D_4044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_00 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_1RD1LE_---0LF_0RG1RA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_1LD1RE_---0RF_0LG1LA_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_0RE0LG_1RB0LF_1RE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_0LE0RG_1LB0RF_1LE0RD_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_0RE0LG_1RB1LC_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_0LE0RG_1LB1RC_1LE1LB_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4044_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1RD_1LE1LD_0RB0LC_1RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1LD_1RE1RD_0LB0RC_1LG1LB_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0LE0RE_0RA0LC_0RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RC_0RE0LE_0LA0RC_0LG0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1LD_1LC0LC_1RB1RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1RD_1RC0RC_1LB1LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1RE0RB_1LA---_1LG0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1LE0LB_1RA---_1RG0RC_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB1LD_0LE0LC_1RA0LG_1RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB1RD_0RE0RC_1LA0RG_1LA1LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LF0LD_1LE1LB_1RA---_0RG0LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RF0RD_1RE1RB_1LA---_0LG0RG_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE0LG_1RE0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE0RG_1LE0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LF0RD_0LB1LE_0LC---_1RA0RE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RF0LD_0RB1RE_0RC---_1LA0LE_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_11 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_1RE0LD_0LF0RA_0LB0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0LD1LA_1LE0RD_0RF0LA_0RB0RG_1RD1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_12 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD---_1RE0RF_0LF0RA_1LG1RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD---_1LE0LF_0RF0LA_1RG1LF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1RE0LB_1RA---_1RG1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1LE0RB_1LA---_1LG1RG_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LC_1RE1RA_1LC1LE_0LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RC_1LE1LA_1RC1RE_0RG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_15 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LA_1LE0LE_1RB0LD_0LF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RA_1RE0RE_1LB0RD_0RF0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_1LB1LE_1LD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_1RB1RE_1RD0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4044_17 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD---_1LE1RG_1LF1LA_1RA0LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD---_1RE1LG_1RF1RA_1LA0RE_1LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_18 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1LB_1RA1LC_0RG0LD_---1RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1RB_1LA1RC_0LG0RD_---1LA_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_19 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_20 : ~halts (TM_from_str "1RB0RG_0LC---_0RF0LD_1LE1LD_1LC0LE_0RA1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0LF0RD_1RE1RD_1RC0RE_0LA1LG_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_21 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RE0LD_1LC0LF_1RA1RC_0LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1LE0RD_1RC0RF_1LA1LC_0RG0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_22 : ~halts (TM_from_str "1RB0RG_0LC1LB_---0RD_1LE0LC_0LF1LF_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_---0LD_1RE0RC_0RF1RF_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_23 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1LD_1LE1LG_1LF0LD_1RD1RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1RD_1RE1RG_1RF0RD_1LD1LC_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4044_24 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF1RD_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF1LD_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
