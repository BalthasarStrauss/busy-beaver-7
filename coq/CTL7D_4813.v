(* CTL7D_4813.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4813) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4813_00 : ~halts (TM_from_str "1RB0RA_0RC0LC_0RD0LF_1LD0LE_1LB0LG_0RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0LD0RF_1RD0RE_1RB0RG_0LG0RE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4813_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD0RE_0LE1RA_1RC1RF_0LB---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD0LE_0RE1LA_1LC1LF_0RB---_0RB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_02 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RB_0LD1RE_1LF---_1LG0LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0LB_0RD1LE_1RF---_1RG0RE_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_03 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD0LA_1LE1RC_0LF0LE_1RF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD0RA_1RE1LC_0RF0RE_1LF1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_04 : ~halts (TM_from_str "1RB0RA_1LC---_1RC0LD_1LE0LC_0RF1LD_0RA1RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC---_1LC0RD_1RE0RC_0LF1RD_0LA1LG_1LE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_05 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_1LB0LG_0RB1RF_1LG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_1RB0RG_0LB1LF_1RG1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_---1RD_1RA1LE_1LG0LF_1LE0LB_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_---1LD_1LA1RE_1RG0RF_1RE0RB_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LC_1LE0LG_1RA0LA_0LA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RC_1RE0RG_1LA0RA_0RA1RE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_09 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RE1RD_1RA0LB_0LF1LD_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LE1LD_1LA0RB_0RF1RD_1LA1RG_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_10 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0LA_1RF1RD_0LA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0RA_1LF1LD_0RA1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_11 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0RB_1RF1RD_0LA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0LB_1LF1LD_0RA0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_12 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LD0LC_1RE0LA_1LG1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RD0RC_1LE0RA_1RG1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_13 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LD0LC_1RE0LA_1RG1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RD0RC_1LE0RA_1LG1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LF0LD_1LA1LE_0RG1LF_1RE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RF0RD_1RA1RE_0LG1RF_1LE0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4813_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE1LD_1RC0LE_0LD1LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE1RD_1LC0RE_0RD1RF_1LB1RG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_16 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0RG_1RF1RD_0LA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0LG_1LF1LD_0RA1LA_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0RG_1RF1RD_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0LG_1LF1LD_0RA1LF_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4813_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1RE0LA_1LB1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1LE0RA_1RB1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_19 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RA_1RE0LD_1LF1RG_1LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1LA_1LE0RD_1RF1LG_1RD0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_20 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RB0LC_1RF---_1RA0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1LB0RC_1LF---_1LA0LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_21 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LA_1LF1LE_0LD0LB_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RA_1RF1RE_0RD0RB_1LG0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_22 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LE_1LE---_1RC1LF_1RA0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1LD0RE_1RE---_1LC1RF_1LA0RG_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_23 : ~halts (TM_from_str "1RB0RA_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4813_24 : ~halts (TM_from_str "1RB0RA_1RC1LE_1RD0LA_1RE0LG_1LF0RC_---1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1LD0RA_1LE0RG_1RF0LC_---1RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
