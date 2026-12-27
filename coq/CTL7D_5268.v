(* CTL7D_5268.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5268) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5268_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1LE0RD_0LC0LD_1RG1RF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1RE0LD_0RC0RD_1LG1LF_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5268_01 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1LD_0RE1LC_0LB0LD_1RG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF1RD_0LE1RC_0RB0RD_1LG0RD_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LG1LD_0RE0LC_1RA1LE_0LA1RE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG1RD_0LE0RC_1LA1RE_0RA1LE_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RG1LD_0RE0LF_1RA0RA_0LC1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LG1RD_0LE0RF_1LA0LA_0RC1RF_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_1LE1LC_0RD1RE_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_1RE1RC_0LD1LE_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_0LF1LB_0RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_0RF1RB_0LG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RA0LD_0LC1LE_1LA0LC_0RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LA0RD_0RC1RE_1RA0RC_0LG---_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1LE0LG_0RB0LD_1RA---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_1RE0RG_0LB0RD_1LA---_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5268_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1LE1LB_0RA1LG_1RC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RB_1RE1RB_0LA1RG_1LC1LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA1LD_1RE0LC_1RA0LE_0LG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LA1RD_1LE0RC_1LA0RE_0RG0LC_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA0LF_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA0RF_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RD1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0LE0RE_0LA0LG_1LD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LA_0RE0LE_0RA0RG_1RD---_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0LE0RE_0LA0LG_1LD---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LA_0RE0LE_0RA0RG_1RD---_1RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5268_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LA_1RA0LE_0LC0LE_0RA1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RA_1LA0RE_0RC0RE_0LA1LA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_15 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RB_1LE0LD_0RF0LC_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LB_1RE0RD_0LF0RC_---1LG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_16 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1LF1LE_1LA1LC_0RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1RF1RE_1RA1RC_0LG0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5268_17 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0LE_1LE1RD_1RA1LC_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0RE_1RE1LD_1LA1RC_1LD1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_18 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1LD_1RE1LF_0LF0RA_1LB1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1LD1RD_1LE1RF_0RF0LA_1RB1RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5268_19 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD---_0LE1LF_1LA0LC_1RA0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD---_0RE1RF_1RA0RC_1LA0RE_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5268_20 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD---_0LE1RB_1LF0LC_1RB1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD---_0RE1LB_1RF0RC_1LB1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5268_21 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD---_0LE1RA_1LF0LC_1RA1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD---_0RE1LA_1RF0RC_1LA1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_22 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB---_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5268_24 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0LA_1LF1LE_---1LC_0LG1LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0RA_1RF1RE_---1RC_0RG1RD_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
