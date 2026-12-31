(* CTL7D_6998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6998_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_0RG0LE_1RF1LE_1RA0RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD---_0LG0RE_1LF1RE_1LA0LG_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6998_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1LD0LF_1LG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1RD0RF_1RG---_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LE_1LD1RC_0RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA1RE_1RD1LC_0LG1LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RE_1LE0LG_0RF1LF_0LD1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LE_1RE0RG_0LF1RF_0RD1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_04 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LA_1LA1RF_0LA0RC_1RG1LA_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RA_1RA1LF_0RA0LC_1LG1RA_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_05 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE0LA_1LD1RF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE0RA_1RD1LF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_0LG1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_0RG1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_07 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_---1RE_1LD1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_---1LE_1RD1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6998_08 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD---_1LE0RB_1LF0RE_1LA1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD---_1RE0LB_1RF0LE_1RA1RG_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RG0LD_1RE1LA_0RF---_0RF1RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LG0RD_1LE1RA_0LF---_0LF1LC_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_10 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LA0LD_1RE0RE_0RE1RF_1RC---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RA0RD_1LE0LE_0LE1LF_1LC---_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_11 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RA1RD_1LC0LE_1LE0LF_1LB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_1LA1LD_1RC0RE_1RE0RF_1RB0LG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_12 : ~halts (TM_from_str "1RB0RB_0LC0LE_0RD0LC_1LE1LA_0LF1LC_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_0LD0RC_1RE1RA_0RF1RC_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_13 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD0LC_1LE1LA_0LF1LC_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD0RC_1RE1RA_0RF1RC_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_14 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1LG_1LE---_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD1RG_1RE---_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6998_15 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LC0LB_0RG0RF_0RC1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_0RC0RB_0LG0LF_0LC1LE_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6998_16 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RF1RD_0RB0LB_1LD0RG_---0RE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LF1LD_0LB0RB_1RD0LG_---0LE_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_17 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RF1LD_0LE0LF_0RC0LF_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1LF1RD_0RE0RF_0LC0RF_1RD1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_18 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1RE_0LC1LC_1LD0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1LE_0RC1RC_1RD0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_19 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LD0RA_1RG1LE_1RC0LF_0LB---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_0RD0LA_1LG1RE_1LC0RF_0RB---_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_20 : ~halts (TM_from_str "1RB0RD_1RC1RB_0LA1LA_0RE0RG_0RF0LF_1LF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_0RA1RA_0LE0LG_0LF0RF_1RF1RA_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_21 : ~halts (TM_from_str "1RB0RE_0RC1LB_0LD0RE_0LA0LC_1LF1RE_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_0RD0LE_0RA0RC_1RF1LE_1RG0RB_1RD---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6998_22 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LB0LD_1RE1LC_1RF---_1RG0RF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RB0RD_1LE1RC_1LF---_1LG0LF_1LA1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_23 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD0LB_0RE1RG_1RF1RD_1RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD0RB_0LE1LG_1LF1LD_1LA1RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6998_24 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA0LB_1RE1RD_0RB0LF_1LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA0RB_1LE1LD_0LB0RF_1RG0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
