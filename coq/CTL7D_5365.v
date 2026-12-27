(* CTL7D_5365.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5365) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_00 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LD0RC_1RA0LE_0LF1LD_1LA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0RD0LC_1LA0RE_0RF1RD_1RA1RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5365_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1LE1LD_0RF0LE_1RG1RB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA---_1RE1RD_0LF0RE_1LG1LB_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_02 : ~halts (TM_from_str "1RB1RD_1RC1LE_0RD0LE_1LE1RA_1RA0LF_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0LD0RE_1RE1LA_1LA0RF_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5365_03 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RD1LC_1RA1LB_1RF0RG_0RB---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RE_0LD1RC_1LA1RB_1LF0LG_0LB---_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_04 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RD1LA_1RA0RF_1LF1LE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LD1RA_1LA0LF_1RF1RE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RD1LA_1RA1RF_0LC1LE_---1RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LD1RA_1LA1LF_0RC1RE_---1LG_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_06 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0LA_0LA1RA_1RF0LF_0LG0RC_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0RA_0RA1LA_1LF0RF_0RG0LC_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5365_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RC_1RA0LF_1LD0RB_0LG1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LC_1LA0RF_1RD0LB_0RG1RE_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_08 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD0RE_0LE0RB_1LB1RF_0LA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD0LE_0RE0LB_1RB1LF_0RA0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_09 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0LA_1LE---_1LB0RF_1RC1RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0RA_1RE---_1RB0LF_1LC1LA_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_10 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0LA_1LE---_1LB0RF_1RC1RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0RA_1RE---_1RB0LF_1LC1LA_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_11 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0LG_1LA---_0LF1LE_0RA0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0RG_1RA---_0RF1RE_0LA0RF_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_12 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---1RF_1RG0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---1LF_1LG0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_13 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_14 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1LG0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1RG0LA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_15 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_16 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0RA0LC_---1RF_1LG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0LA0RC_---1LF_1RG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_17 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5365_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RA1RD_0RG1RC_0LB1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_0LA1LD_0LG1LC_0RB1LB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5365_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_1RB0RE_1RF0LG_---1LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_1LB0LE_1LF0RG_---1RG_1RD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5365_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_1LB1RB_1RF0RA_1RA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_1RB1LB_1LF0LA_1LA0RA_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_21 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LB_---1RF_1RG0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RB_---1LF_1LG0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_22 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5365_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LB_1RA1RG_---0RF_1RD1RF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RB_1LA1LG_---0LF_1LD1LF_1RA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5365_24 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
