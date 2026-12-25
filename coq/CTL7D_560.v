(* CTL7D_560.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 560) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_00 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0LD1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_01 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0LG_1RE0LC_1RA0RF_1RC1RE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0RG_1LE0RC_1LA0LF_1LC1LE_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_02 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RG_1LE0LF_1RF0LD_1RB1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LG_1RE0RF_1LF0RD_1LB1RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_03 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RG_1RE1LE_0LF1LD_1LG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LG_1LE1RE_0RF1RD_1RG0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_04 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LC_1RE1RA_1RF1RA_1LG1RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RC_1LE1LA_1LF1LA_1RG1LF_1RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_05 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LD_1RE1LG_1LF0LA_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RD_1LE1RG_1RF0RA_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_06 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_07 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LE_1LC1RG_1RF0LC_1LF1LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RE_1RC1LG_1LF0RC_1RF1RC_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_08 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LC_1RE0RA_0LF1LG_0RC0LE_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RC_1LE0LA_0RF1RG_0LC0RE_1RF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_560_09 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RF_1LE0LG_0LA0LD_0RG0RB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1LF_1RE0RG_0RA0RD_0LG0LB_0RA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_10 : ~halts (TM_from_str "1RB0RC_0RC0LB_0RD1RG_1LE1RE_0LF0LD_1LB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_0LD1LG_1RE1LE_0RF0RD_1RB0RD_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_11 : ~halts (TM_from_str "1RB0RC_0RC0LB_0RD1RG_1LE1RE_0LF0LF_1LB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_0LD1LG_1RE1LE_0RF0RF_1RB0RD_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_560_12 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RD_1LE1RF_1LB1LE_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD1LD_1RE1LF_1RB1RE_---0LG_1RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_13 : ~halts (TM_from_str "1RB0RC_0RC0LB_1RD0LG_1RE1RA_0RF0LA_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1LD0RG_1LE1LA_0LF0RA_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_14 : ~halts (TM_from_str "1RB0RC_0RC0LD_0RD0RG_1LD0LE_0LA1RF_0RA---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_0LD0LG_1RD0RE_0RA1LF_0LA---_1LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_15 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0RE_0LE1LB_1RA0LF_0LG1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0LE_0RE1RB_1LA0RF_0RG1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_16 : ~halts (TM_from_str "1RB0RC_0RC0LD_1RD1RF_1RE1LG_1LC0LA_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1LD1LF_1LE1RG_1RC0RA_0RB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_17 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LC1RD_0RG1LB_1RF1LF_1RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RC1LD_0LG1RB_1LF1RF_1LG1RD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_18 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD0RF_1LE0LB_1LF0LD_1RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1RD0LF_1RE0RB_1RF0RD_1LA0RC_---1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_19 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD---_1RE1LB_1LF0LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD---_1LE1RB_1RF0RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_20 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LE_1LC0RG_1LF---_1LA0LF_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RE_1RC0LG_1RF---_1RA0RF_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_21 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0RF_0LE0LD_1RF1RC_1RG---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0LF_0RE0RD_1LF1LC_1LG---_0RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_22 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD1RF_1RE0LD_1RA0LC_1LG---_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD1LF_1LE0RD_1LA0RC_1RG---_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_23 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LA1LG_1RE0LB_1LF0RA_1LC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1RA1RG_1LE0RB_1RF0LA_1RC1RE_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_560_24 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LC1RD_1RB0LE_0LB1LF_1LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1RC1LD_1LB0RE_0RB1RF_1RG---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
