(* CTL7D_6750.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6750) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6750_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LG0LD_1LE0LF_1RC1LD_0RB1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RG0RD_1RE0RF_1LC1RD_0LB1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_---1RD_1LG1RE_1LA0RG_1LG1RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_---1LD_1RG1LE_1RA0LG_1RG1LB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_0LC1RE_0RB0LG_0RE1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF1RA_0RC1LE_0LB0RG_0LE1LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LB_0RE---_0RB1RF_0RF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RB_0LE---_0LB1LF_0LF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6750_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_0RA1RE_1LC1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_0LA1LE_1RC1LF_0LG1LD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6750_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD1LB_1RA1RD_0RD0RA_0LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD1RB_1LA1LD_0LD0LA_0RC0RG_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_06 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0RE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6750_07 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1LE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_08 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LD_0RA1LE_0LF0LE_0RG1RA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RD_0LA1RE_0RF0RE_0LG1LA_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_09 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RE_1LF0RE_1RB0RC_0LE0LG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LE_1RF0LE_1LB0LC_0RE0RG_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_10 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1RA0RC_0RC1RD_1LG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_1LA0LC_0LC1LD_1RG0LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LD_0LE0RA_1LA0LG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RD_0RE0LA_1RA0RG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LD_0LE0RE_1LA0LG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RD_0RE0LE_1RA0RG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_14 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LF_0LE0RA_1LA0LG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RF_0RE0LA_1RA0RG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LG_0LE0RE_1LA0LF_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RG_0RE0LE_1RA0RF_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RE_1LE---_1RA0LA_0LG1LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0LE_1RE---_1LA0RA_0RG1RF_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_17 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RA_1RE0LD_1LA1RE_0RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LA_1LE0RD_1RA1LE_0LG1RD_---1LC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_18 : ~halts (TM_from_str "1RB1LF_1RC1RA_0RD0RA_1RE1LG_1LB0LD_---0LE_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0LD0LA_1LE1RG_1RB0RD_---0RE_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_19 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0LD_1LE1RC_1LA1LE_1LG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0RD_1RE1LC_1RA1RE_1RG1RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_20 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_1LA0LE_0RC0LB_---0LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LB_1RA0RE_0LC0RB_---0RG_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_21 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_22 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1RD_1LE1RA_1LA1LD_0LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1LD_1RE1LA_1RA1RD_0RG0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_23 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE0RD_1LB0RF_1RD0LE_1LE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RE0LD_1RB0LF_1LD0RE_1RE0LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6750_24 : ~halts (TM_from_str "1RB1LG_0LC1LG_1RA1RD_0RE---_1LF0RA_0LB0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RG_1LA1LD_0LE---_1RF0LA_0RB0RG_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
