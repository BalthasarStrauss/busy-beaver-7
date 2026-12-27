(* CTL7D_5081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5081) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_00 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD1LG_1LA1RD_1LE1LC_1LD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD1RG_1RA1LD_1RE1RC_1RD0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD1LG_1LE---_1RC1RA_1LA0LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD1RG_1RE---_1LC1LA_1RA0RA_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD---_1RE0RG_1LE1LA_0LG1RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD---_1LE0LG_1RE1RA_0RG1LG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_03 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RF_1LE0LE_0LA1LD_0RE1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LF_1RE0RE_0RA1RD_0LE1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LD1LE_0LA1LE_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RD1RE_0RA1RE_1RG0RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_05 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1LE_0LA1LE_0LG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1RE_0RA1RE_0RG0RC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_06 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1RE_0LA1LE_0LG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1LE_0RA1RE_0RG0RC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_07 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1RE_0LA1LE_0LG0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1LE_0RA1RE_0RG0LC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_1LE0RG_---1LF_0LA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_1RE0LG_---1RF_0RA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_1LE0RG_---1LF_0LA0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_1RE0LG_---1RF_0RA0RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_10 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1LA_1LC0RG_0LA0LC_0RB1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1RA_1RC0LG_0RA0RC_0LB1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_11 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LA1RD_0RA1RE_0RB0RF_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_0RA1LD_0LA1LE_0LB0LF_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_12 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LA0RD_1RC1LA_1LG1RD_0RB0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RA0LD_1LC1RA_1RG1LD_0LB0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5081_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_1RC0LE_0LD1LA_0LG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE1RD_1LC0RE_0RD1RA_0RG0LD_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LA_0RA1RD_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RA_0LA1LD_1LF1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_15 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LB1RD_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RB1LD_0RG0LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5081_16 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LF1RD_1RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RF1LD_1LB1RG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD0LC_1LA1RE_1RA1RF_1RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD0RC_1RA1LE_1LA1LF_1LG0RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_18 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0LD_1LE0LC_1RA---_1RB1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE0RD_1RE0RC_1LA---_1LB1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_19 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_1RE1LA_0LC1RG_---0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_1LE1RA_0RC1LG_---0RD_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_20 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LC_1LE1RD_0LG1LA_0LA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RC_1RE1LD_0RG1RA_0RA0RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1RC_0RF1LE_0RG1RA_1LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1LC_0LF1RE_0LG1LA_1RA0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_22 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE0LF_1RE1LC_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE0RF_1LE1RC_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_23 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE1RD_0LE0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE1LD_0RE0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5081_24 : ~halts (TM_from_str "1RB1LF_1LC0RG_---1LD_0RE0RC_0LF0LE_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---1RD_0LE0LC_0RF0RE_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
