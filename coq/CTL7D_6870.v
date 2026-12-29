(* CTL7D_6870.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6870) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA0RD_1RC1RE_1LF1RG_0RE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA0LD_1LC1LE_1RF1LG_0LE0RC_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_01 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0RD_1LE1RC_1LF0LG_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0LD_1RE1LC_1RF0RG_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0RD_1LE1RC_1LF1LG_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0LD_1RE1LC_1RF1RG_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_1LE1RC_1LF1LG_1LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_1RE1LC_1RF1RG_1RA1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_04 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_0RB0LF_0LG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_0LB0RF_0RG---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_05 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_1LD0LF_0LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_1RD0RF_0RG---_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1LA_1LD0RB_1RC1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1RA_1RD0LB_1LC1RF_0RG0RF_0LC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6870_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA1LF_1LD1LB_---0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA1RF_1RD1RB_---0LG_0LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0RD_1LE1RC_1LF1LC_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0LD_1RE1LC_1RF1RC_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_09 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1LF_1LA0RF_0LA1RD_---1RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1RF_1RA0LF_0RA1LD_---1LG_0LC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_10 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0LF_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0RF_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_11 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RF_1LA0LG_1LD1LB_0RA---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1LF_1RA0RG_1RD1RB_0LA---_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6870_12 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD0RA_0RE1RG_1LF1LB_0LB1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD0LA_0LE1LG_1RF1RB_0RB1LF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_13 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_1RE1LB_0LB1LA_0RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_1LE1RB_0RB1RA_0LF1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_0LG1RA_0RF1LF_1RD1LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_0RG1LA_0LF1RF_1LD1RD_1RA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_15 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RF_0LE0RC_1LA0LA_1RF1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0LF_0RE0LC_1RA0RA_1LF1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6870_16 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LA1RA_1LA1LD_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_1RA1LA_1RA1RD_1RA1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_17 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RG_1LA1LD_---0RF_1LF1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD1LG_1RA1RD_---0LF_1RF1LG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_18 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RB_0LA---_0RG1LF_1RG1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LB_0RA---_0LG1RF_1LG1RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LE1LD_0LF0RA_1RG0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1RE1RD_0RF0LA_1LG0RG_1LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6870_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RC_1LA0LA_0RD1LA_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LC_1RA0RA_0LD1RA_0RA0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_21 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0LB_1RF1LE_0RA0LC_0RG0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0RB_1LF1RE_0LA0RC_0LG0LD_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6870_22 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD0RD_1LE0RC_1LA1LF_0RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1RD0LD_1RE0LC_1RA1RF_0LC0RG_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_23 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_0RE0RC_1LB1RE_0RE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_0LE0LC_1RB1LE_0LE0RG_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6870_24 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE---_1RF1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE---_1LF1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
