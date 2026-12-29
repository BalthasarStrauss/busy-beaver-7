(* CTL7D_6303.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6303) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6303_00 : ~halts (TM_from_str "1RB0RG_0RC1LA_0RD1LG_1LE1RE_0LE1RF_1RC---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0LD1RG_1RE1LE_0RE1LF_1LC---_1RG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_01 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LB1RD_1RA1RE_1LB0RE_0RC1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RB1LD_1LA1LE_1RB0LE_0LC1RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LC_0LB0RE_1RF---_0RG1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LD0RC_0RB0LE_1LF---_0LG1LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_03 : ~halts (TM_from_str "1RB1LA_1LB1RC_0RG1RD_1LD1LE_1LA1LF_1RE0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1LC_0LG1LD_1RD1RE_1RA1RF_1LE0RE_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_04 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1RC0LF_1RA1RE_---0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1LE0RD_1LC0RF_1LA1LE_---0RG_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_05 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0LA_1LE0RC_1LF1LE_0LB0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0RA_1RE0LC_1RF1RE_0RB0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_06 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LE0RD_1LG0RC_1LF1RA_1LD---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_1RE0LD_1RG0LC_1RF1LA_1RD---_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_---1LD_1LA0RF_1LG1RA_1RD1RA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_---1RD_1RA0LF_1RG1LA_1LD1LA_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD1RG_1RE1RF_1LB0LF_0RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD1LG_1LE1LF_1RB0RF_0LA0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_09 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LB0LE_1LF0LD_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RB0RE_1RF0RD_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RF_0RA0LE_0LE1RA_0RG---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD0LF_0LA0RE_0RE1LA_0LG---_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_11 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_0LG1LE_0LA0LA_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LF_0RG1RE_0RA0RA_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_12 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RB0LE_1LA1LF_0RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LB0RE_1RA1RF_0LG---_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RC1RD_1LE0RB_0RB0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LC1LD_1RE0LB_0LB0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_14 : ~halts (TM_from_str "1RB1LD_1LC1RA_---1LA_0LE0RB_1LF0LF_1RG0RB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_---1RA_0RE0LB_1RF0RF_1LG0LB_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_15 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LG1LA_0LE0RB_0LG0LF_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RG1RA_0RE0LB_0RG0RF_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_16 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RB_1LG0RB_1LA1LF_0LD---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LB_1RG0LB_1RA1RF_0RD---_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_17 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LD0RB_1RD0LE_1LF1RB_---0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RD0LB_1LD0RE_1RF1LB_---0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_18 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6303_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RE_1LG1LC_0RB0LF_---0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LE_1RG1RC_0LB0RF_---0RD_1RA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_20 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_0LD1RA_1LE0RB_0RG0RB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD---_0RD1LA_1RE0LB_0LG0LB_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_21 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD1LG_1LE1LF_0LE0RF_1RC---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_0LD1RG_1RE1RF_0RE0LF_1LC---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_23 : ~halts (TM_from_str "1RB1LF_0RC1RD_1RD0RC_1RE0LA_1LA1RB_---1LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1LD0LC_1LE0RA_1RA1LB_---1RG_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6303_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_---1LE_0LF1LA_0LG1RB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LC_---1RE_0RF1RA_0RG1LB_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
