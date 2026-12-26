(* CTL7D_2004.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2004) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_00 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1RE1RA_1LC1LE_1RG1RF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1LE1LA_1RC1RE_1LG1LF_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_01 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1LD_0LE0LG_1LC1LE_1RA1LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LF1RD_0RE0RG_1RC1RE_1LA1RF_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_02 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE0LA_0LF0RF_1RC1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE0RA_0RF0LF_1LC1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1LD_0RE1LA_1LC1RD_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF1RD_0LE1RA_1RC1LD_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1LD_1LE0LA_1RA0RC_1RG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF1RD_1RE0RA_1LA0LC_1LG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_05 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_0RE1LA_1LC1RD_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LF1RD_0LE1RA_1RC1LD_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_06 : ~halts (TM_from_str "1RB0RF_1LC0LF_---1LD_1RE1LB_1LG0LA_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_---1RD_1LE1RB_1RG0RA_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_1LE0RB_0RA0LD_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_1RE0LB_0LA0RD_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LC_1LE0LC_1LA0LG_1RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RC_1RE0RC_1RA0RG_1LA0RE_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_1LE1LG_1LB0LC_1RA0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0RD_1RE1RG_1RB0RC_1LA0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_0LE1LG_0LB1LD_1RE0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_0RE1RG_0RB1RD_1LE0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2004_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE---_1RF0LB_1RG1RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE---_1LF0RB_1LG1LG_1RG0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE---_0LF1RB_0LG1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE---_0RF1LB_0RG1RF_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_0LE0LF_0RE1LB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_0RE0RF_0LE1RB_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LF1LD_1RE0LG_---0RC_1RA0LC_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RF1RD_1LE0RG_---0LC_1LA0RC_1LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LA0LD_1RE0LA_0RA1RA_0LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RA0RD_1LE0RA_0LA1LA_0RB1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1RC_1LE1LD_1RA0LC_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1LC_1RE1RD_1LA0RC_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0RB0LB_1RB1RA_0RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_0LB0RB_1LB1LA_0LG0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_18 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RD_1LE0RC_1RG1LF_0LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LD_1RE0LC_1LG1RF_0RB0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_19 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1LB_0LE0LD_1RE0RA_---1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RD1RB_0RE0RD_1LE0LA_---1LG_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1LB_1LE0LC_0RA0RD_0RA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1RB_1RE0RC_0LA0LD_0LA1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_21 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LB_---0RF_0RG1RA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RB_---0LF_0LG1LA_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2004_22 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LF1RB_0LB1LE_1LD---_1RA1RG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RF1LB_0RB1RE_1RD---_1LA1LG_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_23 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD0LC_0LE1RG_1RE0RF_0RB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD0RC_0RE1LG_1LE0LF_0LB1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2004_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0LE0RG_0RA0LC_0RD1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RC_0RE0LG_0LA0RC_0LD1LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
