(* CTL7D_2797.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2797) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2797_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RG0RE_1LB0RF_1LB1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1LG0LE_1RB0LF_1RB1LD_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_0LE0LE_1LA1RE_1LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_0RE0RE_1RA1LE_1RD1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_02 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0LB_1LB1RE_1RF0RD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RA0RB_1RB1LE_1LF0LD_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA1LB_0RA0RA_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA1RB_0LA0LA_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_04 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0LA_0RA0RE_0LG1LC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0RA_0LA0LE_0RG1RC_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_06 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RD_1LE0RE_0LB0LA_0LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LD_1RE0LE_0RB0RA_0RC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LE0LA_0RD0LB_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LC_1RE0RA_0LD0RB_1RG1RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RB_1LE1LD_1LA1LG_1RG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LB_1RE1RD_1RA1RG_1LG---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2797_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RA_1LE0LD_1LF0LC_1RC0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LA_1RE0RD_1RF0RC_1LC0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_11 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD1RG_1RE0RF_1LA1LA_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD1LG_1LE0LF_1RA1RA_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_12 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LG1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_14 : ~halts (TM_from_str "1RB1LG_0LC0RA_---0RD_1LE1RG_1LF1LG_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_---0LD_1RE1LG_1RF1RG_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_15 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0RE0LA_0LB1RE_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0LE0RA_0RB1LE_1LB1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_16 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1LA_0RF1RE_---1RD_1RC0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA1RA_0LF1LE_---1LD_1LC0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_17 : ~halts (TM_from_str "1RB1LG_0LC1RC_1LE0LD_1LC0RA_1LA0LF_---0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1RE0RD_1RC0LA_1RA0RF_---0LD_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_18 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RG_1LE1RA_1RB1LF_0LB1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LG_1RE1LA_1LB1RF_0RB1RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_19 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RA_1LE---_1LA1LF_0LA1LE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1LA_1RE---_1RA1RF_0RA1RE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_20 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2797_21 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RE_1LE0RB_0LF0LD_0LA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LE_1RE0LB_0RF0RD_0RA1RF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_22 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RB_1LE---_1LF0LG_0LA0LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LB_1RE---_1RF0RG_0RA0RE_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_23 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RE0LD_1LB0LA_0RA0RF_0RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LE0RD_1RB0RA_0LA0LF_0LC0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2797_24 : ~halts (TM_from_str "1RB1LG_1LC0LE_0RA1LD_0LC0RB_0LG1RF_0RD---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0LA1RD_0RC0LB_0RG1LF_0LD---_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
