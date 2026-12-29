(* CTL7D_6839.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6839) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_00 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE0RG_0RE0RF_1LC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE0LG_0LE0LF_1RC---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE0RG_0RE0RF_1LC---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE0LG_0LE0LF_1RC---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_02 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE0LD_1RC1LA_0RE1RF_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE0RD_1LC1RA_0LE1LF_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_03 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RF0LD_1RE1LA_0RE1RC_0LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LF0RD_1LE1RA_0LE1LC_0RA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF0LD_1RE1LA_0RE0RC_1LD0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LF0RD_1LE1RA_0LE0LC_1RD0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_05 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA0RD_0RA1RE_1LB0RC_0LE0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA0LD_0LA1LE_1RB0LC_0RE0LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_06 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RF0LD_1RE---_0RE0RC_1LG0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1LF0RD_1LE---_0LE0LC_1RG0RC_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6839_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_0LF1RF_0RG0RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_0RF1LF_0LG0LE_1LA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1RD_0RB1LE_0RD1LA_0LC1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1LD_0LB1RE_0LD1RA_0RC1LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6839_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1RD_0RB1RE_0RD1LB_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1LD_0LB1LE_0LD1RB_---1LC_1RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6839_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0RD_1LE0RC_1LA1LG_---0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0LD_1RE0LC_1RA1RG_---0LD_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6839_11 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LC_1RE0RG_1LF0RC_1LD1LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RC_1LE0LG_1RF0LC_1RD1RE_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_12 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD0RA_0LE0RA_1RA1LF_1LG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1LD0LA_0RE0LA_1LA1RF_1RG1RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_13 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RA_0LE0RA_1RA1LF_1LG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD0LA_0RE0LA_1LA1RF_1RG1RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RE_1LA1RD_1LF1RE_0RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD0LE_1RA1LD_1RF1LE_0LG1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_15 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0RD_1LA1RD_1LC0RF_---0RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0LD0LD_1RA1LD_1RC0LF_---0LE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6839_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0LE1LE_0RF1LE_0RA1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0RE1RE_0LF1RE_0LA1LA_1LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6839_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0LE1RD_0RF1LE_0RA1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0RE1LD_0LF1RE_0LA1LA_1LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6839_18 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA1LD_0LE0LF_0RF1LE_0RB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1LA1RD_0RE0RF_0LF1RE_0LB0RA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_19 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RA0LD_1LB0RE_---0RF_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LA0RD_1RB0LE_---0LF_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_20 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6839_21 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1RE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1LE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6839_22 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LD0LG_0LE0LD_1LF0RC_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LB_1RD0RG_0RE0RD_1RF0LC_0LA0RC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6839_23 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LD1LG_0LE0LD_1LF0RC_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LB_1RD1RG_0RE0RD_1RF0LC_0LA0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6839_24 : ~halts (TM_from_str "1RB0RA_0RC0RD_1RD1RG_1RE0LF_1RF0RA_1LD1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1LD1LG_1LE0RF_1LF0LA_1RD1RF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
