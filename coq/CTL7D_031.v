(* CTL7D_031.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 31) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_00 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RF_0LB1RB_0LA1RF_1RG0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LF_0RB1LB_0RA1LF_1LG0LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_01 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RF_0LB1RB_0LA1RG_1RG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LF_0RB1LB_0RA1LG_1LG1RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_02 : ~halts (TM_from_str "1RB0LA_0RC1LG_1RD1RF_1LE0RA_1LB0LD_0LE1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_1LD1LF_1RE0LA_1RB0RD_0RE1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_031_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0RG_1LE0LC_1RD0LF_1LC---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD0LG_1RE0RC_1LD0RF_1RC---_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RA_0LE0LG_1LF0LB_0RC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD0LA_0RE0RG_1RF0RB_0LC0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LF_0LE---_0LD1LA_1LB1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RF_0RE---_0RD1RA_1RB1LG_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_0LE0LD_1LF0LC_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_0RE0RD_1RF0RC_1LB1LG_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RA_1LE0LF_1LF1LD_0LA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LA_1RE0RF_1RF1RD_0RA1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_031_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LA_1LE1LF_---1LF_0LA0LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1RA_1RE1RF_---1RF_0RA0RD_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1RA_1LE---_1LG0LF_0LE1RD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1LA_1RE---_1RG0RF_0RE1LD_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE1RG_1RA1RF_0RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE1LG_1LA1LF_0LB0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RG_0RE1LE_1RA1RF_0RB0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1LG_0LE1RE_1LA1LF_0LB0LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_12 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RD0LB_0LA1RE_0RF1RG_1RA0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LD0RB_0RA1LE_0LF1LG_1LA0LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_13 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_---0LE_1RF0LD_0RG1RA_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_---0RE_1LF0RD_0LG1LA_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_14 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_0RF0LE_1RD0LG_1RF1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_0LF0RE_1LD0RG_1LF1LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_15 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_0RF0LE_1RD0LG_1RF1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_0LF0RE_1LD0RG_1LF1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_16 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_0RF0LE_1RD1LG_1RF1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_0LF0RE_1LD1RG_1LF1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_17 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LA0LC_0RG0LF_1RE0LF_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RA0RC_0LG0RF_1LE0RF_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LA0LC_1RF0LE_0RG---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RA0RC_1LF0RE_0LG---_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RF0LD_1LA0LG_1RC0LE_1RF1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LF0RD_1RA0RG_1LC0RE_1LF1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_20 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RG0LD_1LA0LD_---0LF_1RC0LE_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LG0RD_1RA0RD_---0RF_1LC0RE_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_21 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_1LA0LC_0RB0LE_---0RG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_1RA0RC_0LB0RE_---0LG_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_22 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RF1LD_0RE1RA_1LB1LA_1LG0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LF1RD_0LE1LA_1RB1RA_1RG0LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RA0RC_1LE0LF_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LA0LC_1RE0RF_1RG---_0RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_031_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RB1LB_1LE1LD_0RG1RF_---0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LB1RB_1RE1RD_0LG1LF_---0LE_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
