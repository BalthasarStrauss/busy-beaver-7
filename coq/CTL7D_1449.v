(* CTL7D_1449.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1449) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE1LD_1LA1LC_0RF1RE_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE1RD_1RA1RC_0LF1LE_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE1RD_1RA0RC_1RE0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE1LD_1LA0LC_1LE0RG_1RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_02 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LA1RD_0RC0LE_---1RC_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1RA1LD_0LC0RE_---1LC_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_---0RB_1LA0LD_1LE0LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_---0LB_1RA0RD_1RE0RG_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1LA0LC_1LA0RE_0LG1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1RA0RC_1RA0LE_0RG1RG_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LF0RD_1RB1RE_1LA0RC_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RF0LD_1LB1LE_1RA0LC_1RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LC0LD_1RG0LE_0LF1RC_1RD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RC0RD_1LG0RE_0RF1LC_1LD0RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1LC_1LE0RC_1LA1LE_1LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1RC_1RE0LC_1RA1RE_1RC0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_09 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD1LC_1LE0LD_1RF1RG_1RE0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD1RC_1RE0RD_1LF1LG_1LE0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LF_0RA0LE_0LD1LE_0LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RF_0LA0RE_0RD1RE_0RG1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1449_11 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0RG_1RE0LE_1LA1LE_0LE1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0LG_1LE0RE_1RA1RE_0RE1LC_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1449_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RB_1LA1LD_1RG1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LB_1RA1RD_1LG1LA_1LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1449_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RA_0RE0LE_1LF1RB_0LA1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LA_0LE0RE_1RF1LB_0RA1RA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RC_0LE0LA_1LD1LB_1LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LC_0RE0RA_1RD1RB_1RG0RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_15 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LC1RD_---1LE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RC1LD_---1RE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0LA0RB_1LF0RB_1LG1LE_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0RA0LB_1RF0LB_1RG1RE_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1449_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD0RD_1LE1LC_1LA1LG_1RA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0RD0LD_1RE1RC_1RA1RG_1LA0LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_18 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RE1RA_0LD1RF_1LG0RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD---_1LE1LA_0RD1LF_1RG0LD_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_19 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RE1RA_1RB1RF_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD---_1LE1LA_1LB1LF_1RG0LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_20 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1LC_1RE0LA_1RC0RF_1RG1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RD1RC_1LE0RA_1LC0LF_1LG1RD_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_21 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RB1RD_1LE---_1RF1RE_1LA0RC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LB1LD_1RE---_1LF1LE_1RA0LC_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_22 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RD1LD_0RE0LA_1RF1RD_1RA---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LD1RD_0LE0RA_1LF1LD_1LA---_0RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_23 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE1LD_1RC1RD_0LF1LF_---1LA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE1RD_1LC1LD_0RF1RF_---1RA_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1449_24 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LF1RD_1RE---_1RF0LE_1LA0RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RF1LD_1LE---_1LF0RE_1RA0LG_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
