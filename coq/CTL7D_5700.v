(* CTL7D_5700.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5700) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_00 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1LD_1LA0LE_1LD1LF_0RG0LG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---1RD_1RA0RE_1RD1RF_0LG0RG_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_01 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF0RE_0RB0RE_1LG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF0LE_0LB0LE_1RG1RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LA_0RA1RE_0LF0LG_1LC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RA_0LA1LE_0RF0RG_1RC1RD_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0RD_1LA0RE_0LF0LC_1LG---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0LD_1RA0LE_0RF0RC_1RG---_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_04 : ~halts (TM_from_str "1RB0RB_1RC1LB_1RD0RD_1LD0LE_0RA1LF_0LG0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1LD0LD_1RD0RE_0LA1RF_0RG0RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_05 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RA_0RC0LE_0LA0LF_1RD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LA_0LC0RE_0RA0RF_1LD0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD1RD_0RF1LE_1LG1LC_0RA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD1LD_0LF1RE_1RG1RC_0LA---_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5700_07 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LG_0RE0LD_0LC0RF_1RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RG_0LE0RD_0RC0LF_1LA1RF_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_08 : ~halts (TM_from_str "1RB0RC_0LA0RE_0RD1RD_0LE1RC_1LF0RG_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_0LD1LD_0RE1LC_1RF0LG_1RA0RF_1RE---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_09 : ~halts (TM_from_str "1RB0RC_1LB0LC_0RD1RE_1RE---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_0LD1LE_1LE---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_10 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1RC0LE_0LB1LF_1LG0RE_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LA1LD_1LC0RE_0RB1RF_1RG0LE_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1LD_1RA1RE_0LF0LE_0RG1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA1RD_1LA1LE_0RF0RE_0LG1RG_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_12 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LA0RD_1LE1RD_0LA1LF_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RA0LD_1RE1LD_0RA1RF_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RE1LD_1LB0LD_0RD1RE_1LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0LE1RD_1RB0RD_0LD1LE_1RG0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_14 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC1LE_1LG1LF_0RF0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_0RC1RE_1RG1RF_0LF0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_15 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RD0RB_0RA1RE_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LD0LB_0LA1LE_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_16 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LC_1RB1LD_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0LD1RC_1LB1RD_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_17 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RE_0LC1LE_1LB1LF_1RG0RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LE_0RC1RE_1RB1RF_1LG0LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_18 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RC_1LE0RA_0LB---_1LG0LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LC_1RE0LA_0RB---_1RG0RD_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_19 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD1LE_0LF1LA_0LC---_0LB1LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD1RE_0RF1RA_0RC---_0RB1RF_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_20 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LD0LC_0RE1LB_0RF1RE_1RG---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0RD0RC_0LE1RB_0LF1LE_1LG---_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_21 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LG_0RE1LC_1RF1RE_1LA1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RG_0LE1RC_1LF1LE_1RA1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_22 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD0RB_0LE0RG_1RF1LF_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD0LB_0RE0LG_1LF1RF_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_23 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD---_0RE0RB_0RB1LF_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD---_0LE0LB_0LB1RF_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5700_24 : ~halts (TM_from_str "1RB0RD_0RC1RE_1RD0LA_1LB0RG_0RA1LF_1LE0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LE_1LD0RA_1RB0LG_0LA1RF_1RE0RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
