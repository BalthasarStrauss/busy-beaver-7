(* CTL7D_5093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5093) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_00 : ~halts (TM_from_str "1RB1RD_0LC1RE_0RD1LC_1RA1LB_---0RF_1LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LE_0LD1RC_1LA1RB_---0LF_1RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_01 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LC0RA_1RB0LE_1LG1LF_1LG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_1RC0LA_1LB0RE_1RG1RF_1RG1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_02 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RE_1LE---_1RB1LF_1LG0LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RG_1LD1LE_1RE---_1LB1RF_1RG0RE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RE_1LE---_1RB1LF_1RG0LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RG_1LD1LE_1RE---_1LB1RF_1LG0RE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5093_04 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD---_1LD0LE_1LA0LF_1RB1LG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0LD---_1RD0RE_1RA0RF_1LB1RG_1RG1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_05 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD0RE_1LB0LD_1LF1RC_0LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RE_1RD0LE_1RB0RD_1RF1LC_0RA1RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5093_06 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD---_1LE0RD_0LE1LA_0RG0LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD---_1RE0LD_0RE1RA_0LG0RG_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_07 : ~halts (TM_from_str "1RB1RD_1LC---_1RD1LC_1RG0LE_0RC0LF_1RE0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD1RC_1LG0RE_0LC0RF_1LE0RA_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_08 : ~halts (TM_from_str "1RB1RD_1LC0LB_1LD1LA_0RE0LB_0RG1RF_---0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1RD1RA_0LE0RB_0LG1LF_---0LD_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_1LE1LD_0LB0RF_1RA---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1RE1RD_0RB0LF_1LA---_1RB0LG_1LF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0LD_1LB1RG_0RF0RC_1LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0RD_1RB1LG_0LF0LC_1RD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_11 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LG0RD_1RA1LE_0LF---_1RD0LC_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RG0LD_1LA1RE_0RF---_1LD0RC_0RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_12 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_---1RF_0RA1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_---1LF_0LA1LG_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LG0LF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_0RG0RF_1LD0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_14 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LG1RF_0LF0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RG1LF_0RF0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_15 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA---_0RB1LF_0LG0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA---_0LB1RF_0RG0LA_0RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_16 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD0LB_1RA1LE_0RA---_1LG0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD0RB_1LA1RE_0LA---_1RG0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_17 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD0LB_1RA1RE_1RA---_1LG0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD0RB_1LA1LE_1LA---_1RG0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5093_18 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD0LB_1RA1RE_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD0RB_1LA1LE_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5093_19 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RD1LB_0RE0LC_---1RF_0RA1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LD1RB_0LE0RC_---1LF_0LA1LF_1RD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_20 : ~halts (TM_from_str "1RB1RD_1LC0RA_---1LA_1RA0LE_1LF1LE_0RC1LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---1RA_1LA0RE_1RF1RE_0LC1RG_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5093_21 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LE1LD_1LB1RF_1RA0RB_---0LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RE1RD_1RB1LF_1LA0LB_---0RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_22 : ~halts (TM_from_str "1RB1RD_1LC1LE_---0LD_1RE0RF_1LF0LB_1RG0LE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_---0RD_1LE0LF_1RF0RB_1LG0RE_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_23 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_0RG1RE_1RA0LC_0LB1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_0LG1LE_1LA0RC_0RB1RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5093_24 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_0RG1RE_1RA0LC_0LB1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_0LG1LE_1LA0RC_0RB1RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
