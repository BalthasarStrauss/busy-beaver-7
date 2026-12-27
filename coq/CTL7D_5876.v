(* CTL7D_5876.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5876) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_00 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_1RE---_0LC1RA_1LB0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_1LE---_0RC1LA_1RB0RB_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD---_0LD1RA_1LF0RB_1LE0RD_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD---_0RD1LA_1RF0LB_1RE0LD_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_02 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD0LG_1LE---_0RA0LF_1LA0LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD0RG_1RE---_0LA0RF_1RA0RC_0RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_03 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_1LE1LF_0LF1RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_1RE1RF_0RF1LA_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_04 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1LF_0LD1RA_1LF---_1LE1LD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1RF_0RD1LA_1RF---_1RE1RD_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_05 : ~halts (TM_from_str "1RB1LG_1LC---_0RD0LD_1RE0RG_1LF1RF_1RA0LC_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LD0RD_1LE0LG_1RF1LF_1LA0RC_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF0RB_0RE1LG_0RC1RE_1LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RF0LB_0LE1RG_0LC1LE_1RD0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_07 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LA0RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RA0LD_0RD1LE_1RB0LA_1RE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LA0RD_0LD1RE_1LB0RA_1LE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_10 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0LE0LA_1RF1LF_0RB0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1RD_0RE0RA_1LF1RF_0LB0LF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_11 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0LD_0RD0RB_1LA0LF_---1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0RD_0LD0LB_1RA0RF_---1RA_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LA0LD_1LA1LF_1RB1RF_0RB0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RA0RD_1RA1RF_1LB1LF_0LB0RC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA0LE_1RA0RF_0RD0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA0RE_1LA0LF_0LD0LB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_14 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RB_0RA1LE_1LF---_0LA0LA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RB0LB_0LA1RE_1RF---_0RA0RA_0RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_15 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD1LB_0RE---_1LF0RA_0LF1RD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD1RB_0LE---_1RF0LA_0RF1LD_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5876_16 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1RE0LF_1LB1LA_1LG0LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1RD_1LE0RF_1RB1RA_1RG0RD_0LB1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_17 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LD1LB_1RE0RC_---0RF_0RA1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RD1RB_1LE0LC_---0LF_0LA1LG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_18 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD---_1LE1RF_0LF0LG_1RD0LA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_0LD---_1RE1LF_0RF0RG_1LD0RA_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5876_19 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD---_1LE0LG_0RA1LF_1RD0LE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD---_1RE0RG_0LA1RF_1LD0RE_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1RE1LE_0LF0LD_0RB0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1LE1RE_0RF0RD_0LB0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1LE1LF_1LF0RD_0LC0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG0RD_1RE1RF_1RF0LD_0RC0LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_1RA1RE_0RB0RF_0LD0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5876_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RA---_0LC0LF_1LG0RA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_0LA---_0RC0RF_1RG0LA_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5876_24 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LG_0RA0LF_---0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RG_0LA0RF_---0LA_0RE0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
