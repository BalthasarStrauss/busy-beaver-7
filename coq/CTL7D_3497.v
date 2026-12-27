(* CTL7D_3497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3497_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_0LE0LB_1LB1LF_1LE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_0RE0RB_1RB1RF_1RE0RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_---0LE_1LA0LF_1LE1LG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_---0RE_1RA0RF_1RE1RG_1RF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA1RA_0RF---_1LF1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1LD_0RA1LA_0LF---_1RF1LG_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_03 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD0LB_0RE0RG_0RF---_1LC1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1LD0RB_0LE0LG_0LF---_1RC1LA_0RF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LC_1RE0LC_0LF---_0RG1RF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RC_1LE0RC_0RF---_0LG1LF_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RG_0LB1RE_1LF---_1LA0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD0LG_0RB1LE_1RF---_1RA0RA_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RE1LD_0RF1RE_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_1LE1RD_0LF1LE_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LC_1RE1LD_0RF1RE_1LB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RC_1LE1RD_0LF1LE_1RB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_08 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1RE0LG_0LC1RA_1LG1LC_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LF_1LE0RG_0RC1LA_1RG1RC_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD0RD_1RE0LG_1RF---_0LG1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD0LD_1LE0RG_1LF---_0RG1LG_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_10 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_1RF0RF_---1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_1LF0LF_---1LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_11 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LC1RD_1RE1LG_1LF1RA_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RC1LD_1LE1RG_1RF1LA_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_12 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RF_1RE1LA_0LF1RC_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LF_1LE1RA_0RF1LC_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_13 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RF_1LA0LA_1RA0RF_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LF_1RA0RA_1LA0LF_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_14 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD0LB_1RE0LG_1LF1RB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD0RB_1LE0RG_1RF1LB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_15 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD0LB_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD0RB_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_16 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE1LD_1LA1RE_0RA1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_1RE1RD_1RA1LE_0LA1LG_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_17 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LB_1RE1LG_1LF0LC_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD0RB_1LE1RG_1RF0RC_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_18 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RG_1RE1LD_0RA0LF_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LG_1LE1RD_0LA0RF_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_19 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RF_0LG1LE_0RF0LC_1RB0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LF_0RG1RE_0LF0RC_1LB0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3497_20 : ~halts (TM_from_str "1RB0LD_0RC1RE_0RD0RG_1LA1RF_0LA---_1LG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0LD0LG_1RA1LF_0RA---_1RG0LA_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_21 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0RE_0LF0RG_0LA0RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0LE_0RF0LG_0RA0LA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_22 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LC0RG_---0LE_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RC0LG_---0RE_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_23 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LF0RC_---0RA_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RF0LC_---0LA_0LG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3497_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RA_1LA0LG_1RE1RF_0RA---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LA_1RA0RG_1LE1LF_0LA---_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
