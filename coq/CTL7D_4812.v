(* CTL7D_4812.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4812) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_00 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_01 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_0LD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LC0LD_0RE0LE_1RF0RB_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RC0RD_0LE0RE_1LF0LB_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1LD_0RE0LE_---0RF_0LB1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC1RD_0LE0RE_---0LF_0RB1RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_04 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1LC_1LE0RF_1LA0LD_0RC1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1RC_1RE0LF_1RA0RD_0LC1LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LE1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG0RD_---1RE_0RF0RB_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG0LD_---1LE_0LF0LB_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD0LC_1RE1RA_1RG1RF_1RE---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD0RC_1LE1LA_1LG1LF_1LE---_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE0LA_1LB1RD_1RB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1LE0RA_1RB1LD_1LB1RF_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_09 : ~halts (TM_from_str "1RB0LG_1LC1LF_---0LD_1RE0LF_1RF1LA_0RA0LE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_---0RD_1LE0RF_1LF1RA_0LA0RE_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RB0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_11 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF1LD_0LE0LC_1RE0RB_1RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF1RD_0RE0RC_1LE0LB_1LE1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_12 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_0LA0RB_---0LF_0RF1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_0RA0LB_---0RF_0LF1RD_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LE0LA_1RF0LC_1RG0RA_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_1RE0RA_1LF0RC_1LG0LA_0LD0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1LC0RB_---1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1RC0LB_---1LA_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1LC0RF_---1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1RC0LF_---1LA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LE0RD_---1LB_1RF0LB_1RA0RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RE0LD_---1RB_1LF0RB_1LA0LG_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1RE0LD_1RF1RG_1LG0RB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LC_1LE0RD_1LF1LG_1RG0LB_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_18 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD---_1LE0RA_1LG1RF_1RD1RE_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD---_1RE0LA_1RG1LF_1LD1LE_0RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_19 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD1RA_1LE0LF_1RC1LD_1LG1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD1LA_1RE0RF_1LC1RD_1RG1RE_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4812_20 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD---_0RE1RD_1LF0RA_1LA0LB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD---_0LE1LD_1RF0LA_1RA0RB_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_21 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RB_0LF0LE_0RC0LD_1RF1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LB_0RF0RE_0LC0RD_1LF1RA_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_22 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_0RF1LC_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_0LF1RC_1RG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4812_23 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_1LA0LD_0RF0RG_1LB---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_1RA0RD_0LF0LG_1RB---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4812_24 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RF1LD_0LE0RD_1LB1LG_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LF1RD_0RE0LD_1RB1RG_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
