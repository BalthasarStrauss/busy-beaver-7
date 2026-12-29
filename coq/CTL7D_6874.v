(* CTL7D_6874.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6874) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6874_00 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RF_0RA0LE_0LD1LA_0RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD0LF_0LA0RE_0RD1RA_0LA1LC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RD_1RF0LE_---1LA_1LB0RF_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1LD_1LF0RE_---1RA_1RB0LF_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_1RE0RD_1LF0RE_1LA1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_1LE0LD_1RF0LE_1RA1RG_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LE0RB_1LF0RE_1LA1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RE0LB_1RF0LE_1RA1RG_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RC_1LE1RB_1LF0RE_1LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LC_1RE1LB_1RF0LE_1RA1RG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE0LC_1LF1RE_0LG0LD_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LA_---1RD_1RE0RC_1RF1LE_0RG0RD_0LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_06 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LB_1RA0LF_0RA0LC_1RC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RB_1LA0RF_0LA0RC_1LC1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_07 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LB_1RA0LF_0RA0RC_1RC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RB_1LA0RF_0LA0LC_1LC1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1RE1LB_1LG0RA_0RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1LC_1LE1RB_1RG0LA_0LA0RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LG0LD_1LE0LF_1RC1LD_0RB1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RG0RD_1RE0RF_1LC1RD_0LB1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6874_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LB0LD_1LE1LF_1RC1RD_0LG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RB0RD_1RE1RF_1LC1LD_0RG1RD_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE1LF_1LC0LE_0LG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RE1RF_1RC0RE_0RG---_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RD1LB_0RA0LE_1LF0LC_---1LG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1LD1RB_0LA0RE_1RF0RC_---1RG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RD1LB_1LF0LE_1LF1RA_1LG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1LD1RB_1RF0RE_1RF1LA_1RG0RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LB_1LG0LE_1RA1LE_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LD1RB_1RG0RE_1LA1RE_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_15 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0LE1LD_1RA---_0LG0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1RA_0RE1RD_1LA---_0RG0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6874_16 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD0RF_1RE---_1RF0LG_1RG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1LD0LF_1LE---_1LF0RG_1LG0LA_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_17 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---1LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---1RG_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6874_18 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD---_1LE0RB_1RA0LF_1LG0RD_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD---_1RE0LB_1LA0RF_1RG0LD_0RD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_19 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1LG_1LE---_0RG0LF_1LE0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD1RG_1RE---_0LG0RF_1RE0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_20 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD0LA_0LD1LE_1LF1LE_1RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD0RA_0RD1RE_1RF1RE_1LB1LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_21 : ~halts (TM_from_str "1RB0RB_0RC1LE_0LD0RD_1LA0LE_1LC0RF_---1RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_0RD0LD_1RA0RE_1RC0LF_---1LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6874_22 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LF_0LD1LE_1LF0LE_0LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD0RF_0RD1RE_1RF0RE_0RG---_1RA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_23 : ~halts (TM_from_str "1RB0RB_1LB1LC_1RD1RC_1LG0RE_---0RF_0RG0LD_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_1LD1LC_1RG0LE_---0LF_0LG0RD_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6874_24 : ~halts (TM_from_str "1RB0RB_1LC0LC_1LG0LD_1RE---_0RE0RF_1LC1LA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1RG0RD_1LE---_0LE0LF_1RC1RA_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
