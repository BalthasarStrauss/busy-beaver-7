(* CTL7D_6735.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6735) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1RD_1LE0LD_1LA---_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1LD_1RE0RD_1RA---_1RF0LB_0RG1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_01 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RC_0RE0LD_1RF0LA_1RG0RA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LC_0LE0RD_1LF0RA_1LG0LA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_02 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0RB1RF_0LA0RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0LB1LF_0RA0LE_1RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_03 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0LD_0LE0RA_1LF0LG_1RB1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0LD0RD_0RE0LA_1RF0RG_1LB1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB1RF_0RE0LD_0RC---_1LA1RE_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB1LF_0LE0RD_0LC---_1RA1LE_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_05 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6735_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LF_1RE0RB_1LC---_0LA1RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RF_1LE0LB_1RC---_0RA1LA_0LD0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1LE0RE_1LF0RD_1LA1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD---_1RE0LE_1RF0LD_1RA1RG_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LG0RB_1LF0RE_1LA1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RG0LB_1RF0LE_1RA1RG_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0LE1RE_0RF1LE_0RA1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0RE1LE_0LF1RE_0LA1LA_1LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_10 : ~halts (TM_from_str "1RB0RA_0LC0RD_1RB1LA_1RE---_0LF1RC_0LG1LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_1LB1RA_1LE---_0RF1LC_0RG1RE_1RD0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RE1LD_1LC---_1LG1LB_0RA0LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1LE1RD_1RC---_1RG1RB_0LA0RE_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_12 : ~halts (TM_from_str "1RB0RA_0LC1LC_1RF1LD_1LE0LG_0LB1LB_1RA---_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RC_1LF1RD_1RE0RG_0RB1RB_1LA---_1RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_13 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE0LD_1LC1LF_0RA1RC_---1LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_1LE0RD_1RC1RF_0LA1LC_---1RG_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6735_14 : ~halts (TM_from_str "1RB0RA_0RC0RD_1RD0RG_1RE0LF_1RF0RA_1LD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1LD0LG_1LE0RF_1LF0LA_1RD1RF_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6735_15 : ~halts (TM_from_str "1RB0RA_0RC0RD_1RD1RG_1RE0LF_1RF0RA_1LD1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1LD1LG_1LE0RF_1LF0LA_1RD1RF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6735_16 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LG_1LE0LC_1RA0LC_1LC0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1RG_1RE0RC_1LA0RC_1RC0LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6735_17 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LC_0LE0LC_1RF1LC_0RA---_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RC_0RE0RC_1LF1RC_0LA---_0RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_18 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RG_1LE1RF_0LF1LC_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_0RD1LG_1RE1LF_0RF1RC_1RG---_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6735_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1LE1RD_0LF0LG_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_1RE1LD_0RF0RG_1RG---_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_0LF0RG_1LA1LC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RE0RD_0RE---_0RF0LG_1RA1RC_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_21 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LA0LD_1LA0LB_1RA0LF_1LG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RA0RD_1RA0RB_1LA0RF_1RG---_0RD0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_22 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LB_1LF0LE_---0LF_1RG0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LD1RB_1RF0RE_---0RF_1LG0RC_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_23 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE1LD_0LE---_1LF1RB_1RA0LC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE1RD_0RE---_1RF1LB_1LA0RC_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6735_24 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LB_1RA0RF_---0RD_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RD1RB_1LA0LF_---0LD_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
