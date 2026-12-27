(* CTL7D_5095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5095) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5095_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0RE1RG_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0LE1LG_1RF0LE_0RF0RA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5095_01 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_1LC0RG_1LF0RE_0LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_1RC0LG_1RF0LE_0RF0RA_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5095_02 : ~halts (TM_from_str "1RB1RE_0RC1LD_0LD0RF_1LE1LD_1RE1LC_---1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_0RD0LF_1RE1RD_1LE1RC_---1LG_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_03 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RD_1RA0RG_0LF0RD_0LD0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1LD_1LA0LG_0RF0LD_0RD0RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_04 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RE_1LA1LD_---1RF_1RC0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LE_1RA1RD_---1LF_1LC0RG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_05 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD0RC_1LA1LD_0LD0LE_0RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD0LC_1RA1RD_0RD0RE_0LG1LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5095_06 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD---_0LA1RD_1LF0RE_0LF1LA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD---_0RA1LD_1RF0LE_0RF1RA_0LD0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5095_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD---_0LA1RD_1LF0RE_0LF1LA_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD---_0RA1LD_1RF0LE_0RF1RA_0LD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_08 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RF_1LE1LE_0LF0LE_1LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0LF_1RE1RE_0RF0RE_1RA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_09 : ~halts (TM_from_str "1RB1RE_1LC0LD_---0LD_1LE0LG_1RF1LE_1LG0RE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_---0RD_1RE0RG_1LF1RE_1RG0LE_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_10 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA0LD_0LB1LG_0RF---_0RD1RF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0LA0RD_0RB1RG_0LF---_0LD1LF_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_11 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0LD_0LB0RA_1RC1RF_1LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0RD_0RB0LA_1LC1LF_1RC1LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_12 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0LD_0LB0RF_1RC1RG_1RB---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0RD_0RB0LF_1LC1LG_1LB---_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_13 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD0LC_1LA1LG_0RG1RF_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD0RC_1RA1RG_0LG1LF_1LG---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_---0LD_1LE0LF_1RA1RC_1LG0RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_---0RD_1RE0RF_1LA1LC_1RG0LE_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LB0LD_1RE1RC_1RA---_1LG0RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RB0RD_1LE1LC_1LA---_1RG0LE_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LB_0RD1RE_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RB_0LD1LE_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_17 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LB_0RE---_1RA1RC_1LG0RC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RB_0LE---_1LA1LC_1RG0LC_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LC0LF_1RA---_1LG0RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RC0RF_1LA---_1RG0LE_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_19 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RA1RD_0LD---_1LG0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LA1LD_0RD---_1RG0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RE1RC_1RA0RG_0LC0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LE1LC_1LA0LG_0RC0LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5095_21 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LF_1LF---_1LG0RC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1LC0RF_1RF---_1RG0LC_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD1LC_1RA1LE_0LG0LD_---0RC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD1RC_1LA1RE_0RG0RD_---0LC_0LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_23 : ~halts (TM_from_str "1RB1RE_1LC0LG_---0LD_1LE1LG_1LF0LB_1RA1LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_---0RD_1RE1RG_1RF0RB_1LA1RE_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5095_24 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RE0LD_0LC0LB_1LF1RF_0RA1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LE0RD_0RC0RB_1RF1LF_0LA1LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
