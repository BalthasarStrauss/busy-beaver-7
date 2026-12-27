(* CTL7D_6038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_00 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD---_1LA0LE_1LG0RF_1RE0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD---_1RA0RE_1RG0LF_1LE0RC_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_01 : ~halts (TM_from_str "1RB1RB_1LC1LF_---1LD_0LE0LA_0RA0RG_1LB1RG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RF_---1RD_0RE0RA_0LA0LG_1RB1LG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE0RF_0LF0LD_1LG0LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE0LF_0RF0RD_1RG0RB_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_03 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1LE1LF_0LF0LE_0RB0RG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1RE1RF_0RF0RE_0LB0LG_0LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RA_1LE0RG_1LB0LE_1RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LA_1RE0LG_1RB0RE_1LD1LC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD0LB_1RE1RF_1LE0LF_1LC1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD0RB_1LE1LF_1RE0RF_1RC1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6038_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1LD_1LE0LD_1LF1RG_1LB0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1RD_1RE0RD_1RF1LG_1RB0RC_1LE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_07 : ~halts (TM_from_str "1RB1RC_1LA1RB_0LD0RC_1LD1LE_1LF0LA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LB_0RD0LC_1RD1RE_1RF0RA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_08 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RC_1RA0LE_0RA1LF_1LD0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LC_1LA0RE_0LA1RF_1RD0RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_09 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RD1LB_---0RE_1LF1RE_0RG0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_0LD1RB_---0LE_1RF1LE_0LG0LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_10 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RC0LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LC0RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_11 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LF1RD_1RG1LE_0LF0LE_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_0RF1LD_1LG1RE_0RF0RE_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_12 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LC1LA_1LB0RE_---0RF_0RD0LG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RC1RA_1RB0LE_---0LF_0LD0RG_1RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6038_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0LA_1LE0LF_0RA1LF_1LG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0LD0RA_1RE0RF_0LA1RF_1RG0RA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_14 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE1LF_1LE0RD_0RG0RE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE1RF_1RE0LD_0LG0LE_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6038_15 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RF1RA_1LE---_0LG0LC_0LD0RC_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LF1LA_1RE---_0RG0RC_0RD0LC_0RE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_16 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE---_1LA0RB_1LG0RE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE---_1RA0LB_1RG0LE_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_1LE0RE_1RG1LF_0LD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RB_1RE0LE_1LG1RF_0RD0RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_18 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RE0RG_1LA1LF_0RB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LE0LG_1RA1RF_0LB0LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_19 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1RE---_0RB0RE_1LG0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1LE---_0LB0LE_1RG0LG_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_20 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LG1RA_1LE0RE_1LF0RD_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RG1LA_1RE0LE_1RF0LD_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_21 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD1RF_1LE1RA_0LA1LB_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD1LF_1RE1LA_0RA1RB_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_22 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_0RE1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LC0RE_0LE1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_23 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RB1LE_1LA0LF_0RA1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD---_1LB1RE_1RA0RF_0LA1RD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6038_24 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1RG_0RF0LE_1LG0LD_1RA---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD1LG_0LF0RE_1RG0RD_1LA---_1LB0LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
