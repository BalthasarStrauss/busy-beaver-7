(* CTL7D_5416.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5416) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5416_00 : ~halts (TM_from_str "1RB1RA_0RC1RD_1RD---_1LE0RG_1LF1RE_1LG0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1LD---_1RE0LG_1RF1LE_1RG0RE_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5416_01 : ~halts (TM_from_str "1RB1RA_0RC1RD_1RD---_1RE0RG_1LF1RE_1LG0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1LD---_1LE0LG_1RF1LE_1RG0RE_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_02 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0LA_0LE1LD_1LF1LD_0RA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0RA_0RE1RD_1RF1RD_0LA---_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_03 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_1LF1RE_1RD1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_1RF1LE_1LD1LG_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE0LA_1LA0LF_0LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE0RA_1RA0RF_0RG1RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LE0RG_1RF0LC_0LA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_1RE0LG_1LF0RC_0RA0RB_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_06 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RB1LD_1LA0LF_---0RA_0LG0LA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LB1RD_1RA0RF_---0LA_0RG0RA_1RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RB1LD_1LA0LF_---0RA_0LG0LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LB1RD_1RA0RF_---0LA_0RG0RA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_08 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RF1LD_1RA0LE_0LB0LA_0LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LF1RD_1LA0RE_0RB0RA_0RG0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_09 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RC1LD_1RA0LE_1RF0LA_1LF0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0LC1RD_1LA0RE_1LF0RA_1RF0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_0RA1LE_---0RF_1LC1RF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RF_0LA1RE_---0LF_1RC1LF_1RD0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5416_11 : ~halts (TM_from_str "1RB1RA_1RC1LG_0RD0RF_1LE0LB_0RC0LG_1LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_0LD0LF_1RE0RB_0LC0RG_1RF0RA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_12 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD0RF_1LA0LE_1LC1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LC_1RD0LF_1RA0RE_1RC1RE_---0LG_0LE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_13 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RF_1LE1RD_1LB0LD_---0RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LF_1RE1LD_1RB0RD_---0LA_1RC0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_14 : ~halts (TM_from_str "1RB1RB_0LC0RG_0LA1LD_1LE1LC_1RF0LE_1RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LG_0RA1RD_1RE1RC_1LF0RE_1LB1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_15 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LA0LF_0RG1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RA0RF_0LG1RB_1RF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_16 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1LC_1LA1LE_0RE1RF_1LG0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1RC_1RA1RE_0LE1LF_1RG0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_17 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1LC_1LA1LE_0RF1RG_---1RA_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1RC_1RA1RE_0LF1LG_---1LA_0RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_18 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1LC_1LA1LE_0RF1RG_---1RA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1RC_1RA1RE_0LF1LG_---1LA_1RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_19 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RG1RD_0LE1LD_1LA0LF_0RC1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LG1LD_0RE1RD_1RA0RF_0LC1RB_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5416_20 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_0LE1LC_1RA0LE_---1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_0RE1RC_1LA0RE_---1LG_1RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_21 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD0LB_1RE1LG_1RA---_0RA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RD0RB_1LE1RG_1LA---_0LA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_22 : ~halts (TM_from_str "1RB1RB_1LC1RD_0RD1LC_1RF0LE_0LC0RG_1RE---_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LD_0LD1RC_1LF0RE_0RC0LG_1LE---_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_23 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RD1LD_1LE0LC_0RF1LG_---1RE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LD1RD_1RE0RC_0LF1RG_---1LE_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5416_24 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD1LC_1RE1LA_1RA0RF_---1RG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD1RC_1LE1RA_1LA0LF_---1LG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
