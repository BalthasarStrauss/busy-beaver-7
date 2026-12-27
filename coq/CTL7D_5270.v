(* CTL7D_5270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RG_1LB0LE_1RC0LF_---0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LG_1RB0RE_1LC0RF_---0RC_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LE1LE_0RF0LA_1LC0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_1RE1RE_0LF0RA_1RC0LG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_02 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LA1RE_1LE1LB_1RG1RF_---0LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RA1LE_1RE1RB_1LG1LF_---0RD_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD0RG_1LA---_0LG1LF_1RC0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_0LD0LG_1RA---_0RG1RF_1LC0RE_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5270_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LC1LD_0LE1LD_0RA0LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RC1RD_0RE1RD_0LA0RD_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_05 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1LC_1LF1LE_1LA0LG_0LA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0LD1RC_1RF1RE_1RA0RG_0RA0LC_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RD_1RE0LD_1RF1LG_0LA0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LD_1LE0RD_1LF1RG_0RA0LG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5270_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LB0RD_1LE1RB_1LF0LG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RB0LD_1RE1LB_1RF0RG_1RA0RA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_08 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD1RE_0LA1LF_1LD0RG_1LA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD1LE_0RA1RF_1RD0LG_1RA---_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RG_1LA1LE_1LF1LE_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LG_1RA1RE_1RF1RE_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_10 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD0LG_0LE0RB_---1LF_0LC1LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD0RG_0RE0LB_---1RF_0RC1RG_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_11 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RG1RD_1LA0LF_---1LF_1LC1LA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LG1LD_1RA0RF_---1RF_1RC1RA_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LC_1LE0LE_1RB1LF_0LG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RC_1RE0RE_1LB1RF_0RG1RF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5270_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1LF_0LA0RG_---1LF_1LD0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD1RF_0RA0LG_---1RF_1RD0RG_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RA_---1LC_1RG0LF_1RA0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0RD1LA_---1RC_1LG0RF_1LA0RA_0LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_15 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_1RE1LD_0RB1LF_---0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_1LE1RD_0LB1RF_---0RG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_16 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RG_0LB0LE_1RA0LF_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LG_0RB0RE_1LA0RF_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5270_17 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LA_0LE1LG_1RA0LF_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LD1RA_0RE1RG_1LA0RF_1RB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5270_18 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0LE1LG_1RA0LF_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0RE1RG_1LA0RF_1RB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_19 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LD0RB_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RD0LB_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_20 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_0LE0LF_0RA1RA_1RG1LB_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_0RE0RF_0LA1LA_1LG1RB_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_21 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LC0RC_0RB0LC_0RF1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RC0LC_0LB0RC_0LF1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_22 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_1RF0RE_1LB0LC_0LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_1LF0LE_1RB0RC_0RG0LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5270_23 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1RG_1LE1LD_1LF0LE_0RG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1LG_1RE1RD_1RF0RE_0LG0RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5270_24 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LE1RD_1LA1LE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RE1LD_1RA1RE_0RC1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
