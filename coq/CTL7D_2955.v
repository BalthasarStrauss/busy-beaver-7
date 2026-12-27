(* CTL7D_2955.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2955) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LC0LD_1RA0RF_1LF0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RC0RD_1LA0LF_1RF0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2955_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RE1LG_0RA1RF_1RA---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LE1RG_0LA1LF_1LA---_0LG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1RD_0RC1LB_---0RF_0RG0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1LD_0LC1RB_---0LF_0LG0RG_1RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_0LE0LG_0RA1LB_0LE1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RB_0RE0RG_0LA1RB_0RE1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_04 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF0RD_1RG0LE_1RC1LE_1LG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF0LD_1LG0RE_1LC1RE_1RG0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2955_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD0LD_1LE1RF_1RF0LG_1LA1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD0RD_1RE1LF_1LF0RG_1RA1LD_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RF0LD_0LE0LC_1LC1RG_---0RE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LF0RD_0RE0RC_1RC1LG_---0LE_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_07 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_08 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD0RF_1LE---_1LF1LE_1RF0LA_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD0LF_1RE---_1RF1RE_1LF0RA_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RE_0LA1LD_0RF0RD_0RG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LE_0RA1RD_0LF0LD_0LG---_0RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_10 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD1LE_1LE1LC_0RB0RG_0LA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0RD1RE_1RE1RC_0LB0LG_0RA---_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_11 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1RF_0RE---_1LE0LA_1RG0LA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD1LF_0LE---_1RE0RA_1LG0RA_1LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_12 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0RD_1RE0LA_---0RF_1RA1RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0LD_1LE0RA_---0LF_1LA1LF_1RD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_13 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_14 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0LF1LC_1RF0RB_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0RF1RC_1LF0LB_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_15 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1RE_1LE1RA_1LF0LE_1RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD1LE_1RE1LA_1RF0RE_1LB0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_16 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0RF_1LE0LG_1LA0RF_1RE0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0LF_1RE0RG_1RA0LF_1LE0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_17 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LD1LC_1RE0LD_0RB0RD_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1RD1RC_1LE0RD_0LB0LD_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_18 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LG1LD_1RE1LA_0RF0RD_1RC0RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RG1RD_1LE1RA_0LF0LD_1LC0LF_---1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2955_19 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0LC_0RE1RF_1LC1RF_1RG1LA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0RC_0LE1LF_1RC1LF_1LG1RA_1LD0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_1RE1LA_1LF0LG_---1LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_1LE1RA_1RF0RG_---1RG_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_21 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD0LA_1LD0LE_1LB1RF_1RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1LD0RA_1RD0RE_1RB1LF_1LG---_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2955_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1RD1LA_1LC0RB_1RF1LE_---0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1LD1RA_1RC0LB_1LF1RE_---0LG_1LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2955_23 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LA_0RE---_1LE1LF_0RA0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1LD1RA_0LE---_1RE1RF_0LA0RG_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2955_24 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1RF_1LE---_1LF0LF_0RG0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1LD1LF_1RE---_1RF0RF_0LG0RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
