(* CTL7D_3633.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3633) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RG_0RE1LE_---1RF_0RA1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LG_0LE1RE_---1LF_0LA1LG_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_01 : ~halts (TM_from_str "1RB1LC_0LC0RD_0RD1LA_1RE1LE_0LA1RF_0RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0LD1RA_1LE1RE_0RA1LF_0LG0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_02 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF1LD_0LE0LA_1LA1RE_---1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF1RD_0RE0RA_1RA1LE_---1LG_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_03 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD1LA_0RE0RA_---1RF_1RC0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD1RA_0LE0LA_---1LF_1LC0LG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD1LF_1LE1RC_0RA1LE_0LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD1RF_1RE1LC_0LA1RE_0RE0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3633_05 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1LG_0LE0RF_1RF0LC_0RD1RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD1RG_0RE0LF_1LF0RC_0LD1LB_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RE_1RB1RC_1RA0LF_0LG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0LE_1LB1LC_1LA0RF_0RG---_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1LD0LE_1RA1RF_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1RD0RE_1LA1LF_0LG0LA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---1RE_0LF0LC_1RA0RF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---1LE_0RF0RC_1LA0LF_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_10 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD0LB_0LE0LD_1RE0RF_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1RD0RB_0RE0RD_1LE0LF_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LF_0LE0LD_1RE0RB_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1RF_0RE0RD_1LE0LB_1RG0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LF_0RE1RD_1RC---_0LA1LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RF_0LE1LD_1LC---_0RA1RG_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD1LA_1RE1RG_1LA1RF_---0RB_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD1RA_1LE1LG_1RA1LF_---0LB_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_0LA0RE_0LC1RF_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_0RA0LE_0RC1LF_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_15 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1LB1RF_---0RF_1LA1RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1RB1LF_---0LF_1RA1LG_0RD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3633_16 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD1LE_---0RC_1RC0LF_1RA1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0LD1RE_---0LC_1LC0RF_1LA1RF_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_17 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LA_1RE0LB_1RB1RF_---1LG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RA_1LE0RB_1LB1LF_---1RG_0LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LA1RA_1RA0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RA1LA_1LA0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_19 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RE0LD_1RC1LC_1RG1RF_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LE0RD_1LC1RC_1LG1LF_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_20 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_21 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LE1LD_0LC0RB_1LA0RB_1RG1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RE1RD_0RC0LB_1RA0LB_1LG1LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_22 : ~halts (TM_from_str "1RB1LC_1RC0LE_0RD1RF_1LE---_1LB0LB_1LA0RG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_0LD1LF_1RE---_1RB0RB_1RA0LG_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_23 : ~halts (TM_from_str "1RB1LD_0LC---_0RA0LD_1RE0LG_0RF0RC_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LA0RD_1LE0RG_0LF0LC_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3633_24 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD0RB_1LA0LC_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD0LB_1RA0RC_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
