(* CTL7D_5801.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5801) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_00 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RB_1LE0RD_1LF---_0RB1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LB_1RE0LD_1RF---_0LB1RA_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RF_0LB1LE_0LD0LA_0RB0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0LF_0RB1RE_0RD0RA_0LB0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD---_0LG0LE_0RE1LA_1RB1RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD---_0RG0RE_0LE1RA_1LB1LG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_03 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RF1LD_1LE0LG_1RF0LB_1RC0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0LF1RD_1RE0RG_1LF0RB_1LC0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_04 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LB1LD_0LE0LF_1RF1LF_0RA0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_1RB1RD_0RE0RF_1LF1RF_0LA0LC_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_05 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD---_0LD1RE_0LA0RG_1LF0RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD---_0RD1LE_0RA0LG_1RF0LE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_06 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE0LF_0LG0LF_1LA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE0RF_0RG0RF_1RA0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_07 : ~halts (TM_from_str "1RB1RA_0RC1LC_1RD1LE_1LC---_1LF0RG_0RA0LE_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RC_1LD1RE_1RC---_1RF0LG_0LA0RE_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_08 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RD_1LE0RC_---1LF_1LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1RD1LD_1RE0LC_---1RF_1RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_09 : ~halts (TM_from_str "1RB1RA_1LC0LB_0LA1LD_0RA1LE_0LG0LF_1RD0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0RA1RD_0LA1RE_0RG0RF_1LD0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_10 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0LG0LB_1RF0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0RG0RB_1LF0LC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_11 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_1LG0LB_---0RC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_1RG0RB_---0LC_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF0LD_1LE1RG_0LC0LE_0RG1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF0RD_1RE1LG_0RC0RE_0LG1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RD0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RA1RE_0RB0RF_0LD0RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LG0LF_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RG0RF_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_1RA1LG_0LC1LF_---0RC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_1LA1RG_0RC1RF_---0LC_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5801_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1RD1LE_1LF0LB_1RG0LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---0RD_1LD1RE_1RF0RB_1LG0RF_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LF0LD_1RE0LC_1RF0RA_0RE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RF0RD_1LE0RC_1LF0LA_0LE1RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5801_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0LE0LC_0RF1LD_1RF1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0RE0RC_0LF1RD_1LF1RB_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_19 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LG1LD_0LE1LF_1RF---_0RG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RG1RD_0RE1RF_1LF---_0LG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_20 : ~halts (TM_from_str "1RB1RA_1RC---_0RD0RG_1LE1LB_0LF0RG_1LG0LA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_0LD0LG_1RE1RB_0RF0LG_1RG0RA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_21 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB1RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_22 : ~halts (TM_from_str "1RB1RA_1RC1RA_0LD---_0RA1LE_0LG0RF_1LC1RG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LA_0RD---_0LA1RE_0RG0LF_1RC1LG_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5801_23 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0LA1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5801_24 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1LA_0RE1RE_1LC1RD_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1RA_0LE1LE_1RC1LD_1RG0RB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
