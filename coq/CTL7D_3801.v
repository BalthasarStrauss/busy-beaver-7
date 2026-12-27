(* CTL7D_3801.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3801) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1LA1LE_0LC0RC_1LE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RF_1RA1RE_0RC0LC_1RE0LA_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_0LA0LE_1RA0LF_0LC0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RE_0RA0RE_1LA0RF_0RC0RB_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_02 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RC_0LF1LE_1LB0LA_0RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LC_0RF1RE_1RB0RA_0LB0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_03 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RE_0LF0LE_1RA0RC_1LA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LE_0RF0RE_1LA0LC_1RA0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_1RF0RC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_1LF0LC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_05 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RC1RD_1LE---_1LB0LF_1RG0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_1LC1LD_1RE---_1RB0RF_1LG0RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_06 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LA_1RE1RB_1LF0LE_0RA0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RA_1LE1LB_1RF0RE_0LA0RG_0RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_07 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RF_1LE0RF_1RA0LB_1RG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LF_1RE0LF_1LA0RB_1LG1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_08 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0LG_1LE1LF_1RA0LD_1RG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD0RG_1RE1RF_1LA0RD_1LG1RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LG_1RE1RA_0LF---_1LG0RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RG_1LE1LA_0RF---_1RG0LF_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_10 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LD0LC_0RE1LB_1RE0LF_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0RD0RC_0LE1RB_1LE0RF_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0RG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0LG---_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_12 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LG1LD_0LE1LG_0LF---_1LG0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RG1RD_0RE1RG_0RF---_1RG0RG_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3801_13 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LA0RE_0LC---_0RG0RC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RA0LE_0RC---_0LG0LC_0LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_14 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_15 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_16 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LD0RB_---1LE_1RA1LF_1LB0LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0RD0LB_---1RE_1LA1RF_1RB0RG_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_17 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD0LC_1RE1RG_1LC1LF_0RC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD0RC_1LE1LG_1RC1RF_0LC1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_18 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_1RE1RF_1LC1LE_---0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_1LE1LF_1RC1RE_---0LA_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_19 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LG_0RA0LE_---0LF_0RD1LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RG_0LA0RE_---0RF_0LD1RD_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_20 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RF_1LF1LE_1RG0LD_0LA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LF_1RF1RE_1LG0RD_0RA1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_21 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_1LB1LE_0LA1LD_1RE0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LF_1RB1RE_0RA1RD_1LE0LE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_22 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE0LB_---1LF_1RA1LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE0RB_---1RF_1LA1RC_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1RE_1LC1RG_1LA1LF_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD1LE_1RC1LG_1RA1RF_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3801_24 : ~halts (TM_from_str "1RB1RB_0LC1LB_1RD1LA_0RE0LA_1LC1RF_---0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1RB_1LD1RA_0LE0RA_1RC1LF_---0LG_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
