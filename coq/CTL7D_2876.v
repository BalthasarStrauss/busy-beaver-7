(* CTL7D_2876.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2876) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_00 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_01 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RB0RD_0LC1RF_1RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LB0LD_0RC1LF_1LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_02 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RC0RD_1LE1RF_0RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LC0LD_1RE1LF_0LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_03 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LD0RB_0LE1LG_0LB1LF_1LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RD0LB_0RE1RG_0RB1RF_1RA0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LD1LC_1RE0LF_---0LA_1LG0LE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1RD1RC_1LE0RF_---0RA_1RG0RE_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_05 : ~halts (TM_from_str "1RB1RC_1LC---_0LD0RA_1LE1RD_0LF1LF_1LG0LC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0RD0LA_1RE1LD_0RF1RF_1RG0RC_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_06 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LC_0LF0RC_1RG0LD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RC_0RF0LC_1LG0RD_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_07 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1LG1LE_1LF0LC_0LA0LG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1RG1RE_1RF0RC_0RA0RG_0RE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1RD_1RA0LE_0LF1LE_1LC1LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1LD_1LA0RE_0RF1RE_1RC1RF_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LE0LD_1LE0RE_1RA0LF_1LG0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RE0RD_1RE0LE_1LA0RF_1RG0RB_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_10 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RD0LB_1RA0RE_0LF1RF_1RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_0LD0RB_1LA0LE_0RF1LF_1LA---_0RC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LB1RF_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RB1LF_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD1LC_0RE0LG_1RB0RF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD1RC_0LE0RG_1LB0LF_1LA0RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2876_13 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0LE_1RF1LE_1RG1LC_1LD1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0RE_1LF1RE_1LG1RC_1RD1LG_1LA0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_14 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_1RB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_1LB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_15 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RA_1LE0LD_0LF---_1LB1LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LA_1RE0RD_0RF---_1RB1RF_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_16 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RF_1RA0LE_0RG0LD_0LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LF_1LA0RE_0LG0RD_0RF0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2876_17 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0LE_0LE0RB_0LF1LC_---0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD0RE_0RE0LB_0RF1RC_---0RG_1LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_18 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_19 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD0LF_1LE0RE_1LA0LB_1LG0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_0LD0RF_1RE0LE_1RA0RB_1RG0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_20 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD---_1LE0RA_0LF1LD_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1RD---_1RE0LA_0RF1RD_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_21 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RD1LD_1LC1RE_1LG1LF_1RB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LD1RD_1RC1LE_1RG1RF_1LB0RE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_22 : ~halts (TM_from_str "1RB1RD_0LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_23 : ~halts (TM_from_str "1RB1RD_0RC0LE_0LD---_1LE1RE_0RG1LF_1RE0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0RD---_1RE1LE_0LG1RF_1LE0RB_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2876_24 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
