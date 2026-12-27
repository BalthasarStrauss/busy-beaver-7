(* CTL7D_5392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_0RB0LA_1LF0RD_0LG1LF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LE_0LB0RA_1RF0LD_0RG1RF_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5392_01 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RC_1LA1RD_1RF1LE_1RC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LC_1RA1LD_1LF1RE_1LC1LG_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_02 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RE_0LB0LA_1RC0RF_0RC1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1LE_0RB0RA_1LC0LF_0LC1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_0LE0RB_1LA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_0RE0LB_1RA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LE0RF_1LA0LD_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LB_1RE0LF_1RA0RD_1LD0LG_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_---0LE_1LA1LE_0RC1RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_---0RE_1RA1RE_0LC1LB_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RB_1LF1LA_1RD0RC_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LB_1RF1RA_1LD0LC_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5392_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD---_0LE0RG_1LF1LE_0LB0LE_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD---_0RE0LG_1RF1RE_0RB0RE_0LF0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_08 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0LF_1RE1RC_1LC0RD_0LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0RF_1LE1LC_1RC0LD_0RG0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RA_0RF1LC_0LC0RG_1RB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0LA_0LF1RC_0RC0LG_1LB1LD_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RE_0LE0RG_1RA1LB_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LE_0RE0LG_1LA1RB_---0RG_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_11 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LC_1RA0RE_1RF1LG_0RC1RF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LD1RC_1LA0LE_1LF1RG_0LC1LF_0RE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RC1LB_1RG1RE_1LA---_0LB0RC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LC1RB_1LG1LE_1RA---_0RB0LC_1LB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_13 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA0RD_0RE1RB_1LA0RG_1LE0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA0LD_0LE1LB_1RA0LG_1RE0RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1RD_0LE1LD_1LA1LG_0RA1LB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1LD_0RE1RD_1RA1RG_0LA1RB_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA1LD_0LE1LG_1LA0LG_0RA---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA1RD_0RE1RG_1RA0RG_0LA---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_16 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1RA1LD_0RF0RD_1RG1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1LA1RD_0LF0LD_1LG1RC_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_1RE0LC_---0RF_1RG1RD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RB_1LE0RC_---0LF_1LG1LD_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_18 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD0LB_1RE0RC_1LF0RD_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1LD0RB_1LE0LC_1RF0LD_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RE1RE_1LF1RB_1LG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LE1LE_1RF1LB_1RG1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_20 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1RB_0RC1RC_1RF0RG_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LE1LB_0LC1LC_1LF0LG_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_21 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RE_1LB1LD_1RA1RF_0RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LE_1RB1RD_1LA1LF_0LG1RF_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_22 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LE_1LB0RC_0RB0LA_0RG---_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0RE_1RB0LC_0LB0RA_0LG---_1RF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5392_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LE0LC_0RA0LD_1LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RE0RC_0LA0RD_1RA0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5392_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1LE---_1RD0LA_1LA0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1RE---_1LD0RA_1RA0RG_1LE0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
