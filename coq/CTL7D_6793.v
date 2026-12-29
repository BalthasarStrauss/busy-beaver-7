(* CTL7D_6793.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6793) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD0RB_1LD1RE_---1RB_1RB0LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD0LB_1RD1LE_---1LB_1LB0RA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1LE0LE_1RF1LE_---1RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LC_1RE0RE_1LF1RE_---1LA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6793_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD1LC_1RE1RB_1LF0LE_1RA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD1RC_1LE1LB_1RF0RE_1LA1RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6793_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD1RB_1RE1RB_1LF0LE_1RA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD1LB_1LE1LB_1RF0RE_1LA1RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_04 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_1LA0RE_1RF0LF_1RC---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_1RA0LE_1LF0RF_1LC---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE1LC_1RF1RC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LE1RC_1LF1LC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LB_1RA0LF_0RA1RB_1LC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RB_1LA0RF_0LA1LB_1RC0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_0RE---_0RB1RF_0RA1RG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_0LE---_0LB1LF_0LA1LG_0RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_0RE---_0RB1RF_0RA1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_0LE---_0LB1LF_0LA1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_0RE---_0RB1RF_0RF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_0LE---_0LB1LF_0LF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RB1RE_0RF1RG_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LB1LE_0LF1LG_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6793_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RF0LD_1RE1LD_0RE1LC_---1RA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LF0RD_1LE1RD_0LE1RC_---1LA_0RG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_12 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RD0RB_0LE1LC_1LF1LE_1RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LD0LB_0RE1RC_1RF1RE_1LG0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6793_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LB_1LA0LB_0RF1LC_1RD0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RB_1RA0RB_0LF1RC_1LD0LA_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6793_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_1LC1LD_0RF1RG_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_1RC1RD_0LF1LG_---1LG_0LA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_15 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1LC1LD_0RF1RG_---1LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1RC1RD_0LF1LG_---1RG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_16 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1LC1LD_0RF1RG_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1RC1RD_0LF1LG_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6793_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RE_1LB1LD_1RF0RE_0RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LE_1RB1RD_1LF0LE_0LA0LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_18 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0RF_1LE0LE_1LB0LD_1RA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD0LF_1RE0RE_1RB0RD_1LA1RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD1LC_1RE0RA_1LF1LG_---1LE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD1RC_1LE0LA_1RF1RG_---1RE_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_20 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_1LF1RE_1RG1LC_1LA---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_1RF1LE_1LG1RC_1RA---_0LG1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_21 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0RF1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0LF1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6793_22 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LE_1LC1RA_1LA1LC_---0RD_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1RE_1RC1LA_1RA1RC_---0LD_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6793_23 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LE_1LC1RA_1LA1LC_---0RD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1RE_1RC1LA_1RA1RC_---0LD_1RB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
