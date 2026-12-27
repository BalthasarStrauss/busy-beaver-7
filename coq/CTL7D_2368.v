(* CTL7D_2368.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2368) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD0RB_1LE1LG_1LF0LB_1LA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RD0LB_1RE1RG_1RF0RB_1RA0RF_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF1LG_0RE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_0LB0LB_1LA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_0RB0RB_1RA0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LD_0LE1LB_1LF0RB_1LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RD_0RE1RB_1RF0LB_1RG0LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1RG_1LE1RF_1LC0LE_0RA---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD1LG_1RE1LF_1RC0RE_0LA---_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_05 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD0RG_1RE1LF_0LD---_1RA1LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1LD0LG_1LE1RF_0RD---_1LA1RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_06 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LF0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RF0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_07 : ~halts (TM_from_str "1RB1RB_1LC0LE_---1RD_0LA1LB_1LF0LD_1RG1LF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_---1LD_0RA1RB_1RF0RD_1LG1RF_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_08 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_1LE0LC_1RA0LF_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_1RE0RC_1LA0RF_0LB0RG_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2368_09 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_0LA1LE_1LG1LF_1LD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_0RA1RE_1RG1RF_1RD0RD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_10 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_11 : ~halts (TM_from_str "1RB1RC_0LA0LG_1LD1RA_---1LE_1RF0LD_1LG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_1RD1LA_---1RE_1LF0RD_1RG1RF_0RE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1LE1LD_1LF0LE_0LA1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1RE1RD_1RF0RE_0RA1LG_1LA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_0LE1LC_1RC0LF_1RB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_0RE1RC_1LC0RF_1LB1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1LD_---0RE_0LF1LE_0RB0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LG1RD_---0LE_0RF1RE_0LB0RC_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_15 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_0RE1RF_1LB0LE_1LE0RB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_0LE1LF_1RB0RE_1RE0LB_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_16 : ~halts (TM_from_str "1RB1RC_1LB1RA_0LD0RF_1LF1LE_1LC0LE_1LG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1LA_0RD0LF_1RF1RE_1RC0RE_1RG1LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_17 : ~halts (TM_from_str "1RB1RC_1LC---_0RE1LD_1LC1LF_0LA1RE_0LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LE1RD_1RC1RF_0RA1LE_0RD0RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_18 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_0LC0RE_0RA1RG_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_0RC0LE_0LA1LG_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LC_0LE0LB_1RA0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RC_0RE0RB_1LA0RG_1LB0LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_20 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RE1LD_0LB0LC_1LA1RF_0RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_0LE1RD_0RB0RC_1RA1LF_0LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2368_21 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0LG0LE_---1LA_0RA0LD_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0RG0RE_---1RA_0LA0RD_0LB1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_22 : ~halts (TM_from_str "1RB1RC_1RC---_0RD1LD_1LE1RF_1LC1LG_0RD1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD1RD_1RE1LF_1RC1RG_0LD1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_23 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RE0RD_0RE1RG_1LF1RA_1LA0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_1LE0LD_0LE1LG_1RF1LA_1RA0LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2368_24 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RD0LB_0RE1RG_1RF1LG_1RA---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1LD0RB_0LE1LG_1LF1RG_1LA---_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
