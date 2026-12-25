(* CTL7D_085.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 85) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_00 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_1RE1LB_1RG0RD_0LB1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1RF_1LE1RB_1LG0LD_0RB1LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD0RF_1RA1LE_1LD0LB_0LD1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_0RD0LF_1LA1RE_1RD0RB_0RD1LG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD0RF_1RA1LE_1LD0LB_1LF1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_0RD0LF_1LA1RE_1RD0RB_1RF1LG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_03 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LE_1RF0LC_0LB1RA_0RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RE_1LF0RC_0RB1LA_0LG---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD0RB_1LE1RG_0LB1LF_0LE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD0LB_1RE1LG_0RB1RF_0RE0LB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_05 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1LE_0LE1LD_1RA0LF_---1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RD1RE_0RE1RD_1LA0RF_---1RG_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_07 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LD1RF_1LE0LD_1RF1LB_---0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RD_1RD1LF_1RE0RD_1LF1RB_---0LG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_08 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_---0LE_0RA0LF_1LE1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_---0RE_0LA0RF_1RE1RG_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_09 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_0RC0LE_0RG0LF_1LE0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_0LC0RE_0LG0RF_1RE0RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_10 : ~halts (TM_from_str "1RB0RA_1RC1RC_1RD0RE_1LE1LF_0LF1LE_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1LD0LE_1RE1RF_0RF1RE_1LA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_11 : ~halts (TM_from_str "1RB0RB_0LC---_0RE1RD_1LE1LG_0RF0LD_1RA1RE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC---_0LE1LD_1RE1RG_0LF0RD_1LA1LE_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_12 : ~halts (TM_from_str "1RB0RB_0LC0LD_1LA1LC_1LB1RE_0RD1RF_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_1RA1RC_1RB1LE_0LD1LF_1LG0RA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_13 : ~halts (TM_from_str "1RB0RB_0LC0RE_0LD1LC_1RE1LB_0RF1LG_1RB1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_0RD1RC_1LE1RB_0LF1RG_1LB1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_14 : ~halts (TM_from_str "1RB0RB_0LC0RF_0RE0LD_1LC1LE_1LC1RA_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_0LE0RD_1RC1RE_1RC1LA_0RA0LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_15 : ~halts (TM_from_str "1RB0RB_0LC1LC_1RD0LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RC_1LD0RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_16 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RA1RD_1LE0RG_1LF0LE_0LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LA1LD_1RE0LG_1RF0RE_0RC0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_085_17 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RA1RD_1LE1RG_1LF0LE_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LA1LD_1RE1LG_1RF0RE_0RC0RF_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_18 : ~halts (TM_from_str "1RB0RB_0RC---_1LD0LE_1RE0LC_1RF1LC_1RG1RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD0RE_1LE0RC_1LF1RC_1LG1LA_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_19 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LE_0RE0LC_0RG0LF_1LE1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1RE_0LE0RC_0LG0RF_1RE1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_20 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LE_1RD0LC_0RG0LF_0RC1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1RE_1LD0RC_0LG0RF_0LC1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_21 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LE_1RD0LC_0RG0LF_0RF1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1RE_1LD0RC_0LG0RF_0LF1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_22 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LE_1RD0LC_0RG0LF_1LE1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1RE_1LD0RC_0LG0RF_1RE1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_23 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0RE0LC_0RG0LF_1LE1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LE_0LE0RC_0LG0RF_1RE1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_085_24 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RC_0LE1RB_0RG0LF_1LE1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LC_0RE1LB_0LG0RF_1RE1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
