(* CTL7D_4560.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4560) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB---_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB---_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_0RD0RE_1LF0LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_0LD0LE_1RF0RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_02 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD---_0RD1RE_1LB0LA_1RG0LF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD---_0LD1LE_1RB0RA_1LG0RF_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_03 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RF1LD_0LE0RE_1RF1LB_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LF1RD_0RE0LE_1LF1RB_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_04 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0LF_1RE---_1LF1RG_0LA1LB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RC_0LD0RF_1LE---_1RF1LG_0RA1RB_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4560_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_0LD1LE_1LC0LE_0RF0RG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_0RD1RE_1RC0RE_0LF0LG_0RB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_06 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LG_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RG_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LE_0LD1LE_0LC1RF_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0RE_0RD1RE_0RC1LF_0LF0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_08 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1LD_1RB1LG_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LF_0RE1RD_1LB1RG_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC1RD_0LF1LA_0LF1LG_1RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RC1LD_0RF1RA_0RF1RG_1LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_1RE0RB_0LC0RF_1RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RB_1LE0LB_0RC0LF_1LG1LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_11 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RB1LB_1LA0RA_1RF1LG_1RD---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1LB1RB_1RA0LA_1LF1RG_1LD---_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RG1LD_0RB1LF_0RC1LE_1LD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LG1RD_0LB1RF_0LC1RE_1RD1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LE_1LG1LF_0RD0LC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_---1RE_1RG1RF_0LD0RC_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1LG_1LA0RF_0LC1LE_1RG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1RG_1RA0LF_0RC1RE_1LG1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_15 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RA_0RB0LD_0RG1LF_---0LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1LA_0LB0RD_0LG1RF_---0RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LE0LD_1LE1LD_1RA---_1LF1LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_0RE0RD_1RE1RD_1LA---_1RF1RC_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_17 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RD1LC_---1RE_1LA0RC_0LG1LF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_1LD1RC_---1LE_1RA0LC_0RG1RF_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_18 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LC0LD_1LE1LD_0RA---_1RG0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_1RC0RD_1RE1RD_0LA---_1LG0LB_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_19 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0RG0RE_1LB0RC_1LF0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0LG0LE_1RB0LC_1RF0RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_20 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF1LC_0RA0RE_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF1RC_0LA0LE_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_21 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RE_1LD1RE_1LA0LD_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LE_1RD1LE_1RA0RD_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_22 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF0RD_1LA1LD_0RG0RC_0LD0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF0LD_1RA1RD_0LG0LC_0RD0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4560_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_0LE---_1LA0LD_0LF1LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LG_0RE---_1RA0RD_0RF1RD_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
