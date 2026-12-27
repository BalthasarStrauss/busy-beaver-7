(* CTL7D_3756.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3756) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA0RG_1LC1LA_1LE0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1RA0LG_1RC1RA_1RE0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RE_0LA0RG_0LD1LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LE_0RA0LG_0RD1RE_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_02 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RB_0RE0LE_1LF1LG_0LB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LB_0LE0RE_1RF1RG_0RB0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_03 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RF_1LA1RG_0LA0RF_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LF_1RA1LG_0RA0LF_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_0LA0RB_0LD1LG_1LG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_0RA0LB_0RD1RG_1RG0RD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3756_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RC_1LA0RF_0LA0LE_---0RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LC_1RA0LF_0RA0RE_---0LG_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE0LA_1LA1LC_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE0RA_1RA1RC_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1LB_1LA1LC_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1RB_1RA1RC_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_1LA0LA_1RA0LD_0LA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LD_1RA0RA_1LA0RD_0RA1LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RD_1LE0RF_0LA0LE_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LD_1RE0LF_0RA0RE_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_10 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LB0RE_0LA0RF_1RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RB0LE_0RA0LF_1LG0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_11 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD1RF_1RE1LG_1LB0LE_0RD---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD1LF_1LE1RG_1RB0RE_0LD---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA1LD_0LD0LG_---0RE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LF_1RA1RD_0RD0RG_---0LE_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA1LD_0RF0LG_0LD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA1RD_0LF0RG_0RD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RA_1RC0RG_0LB0RF_---0LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LA_1LC0LG_0RB0LF_---0RC_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_15 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA1LF_0LA1LF_0LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA1RF_0RA1RF_0RG0LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_16 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LD_0LD0LG_0LC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RD_0RD0RG_0RC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_17 : ~halts (TM_from_str "1RB1LE_1LC---_1LA0LD_1LE0RF_1LF1LB_1RG0LG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RA0RD_1RE0LF_1RF1RB_1LG0RG_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_18 : ~halts (TM_from_str "1RB1LE_1LC---_1LF1LD_0RE1LG_1RG0LC_1LE1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RF1RD_0LE1RG_1LG0RC_1RE1RF_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_19 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_0RG1RE_1LF0RC_1LC0LF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LA1LD_0LG1LE_1RF0LC_1RC0RF_1RE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_20 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA0LD_1RC1LC_---1LF_0LC0LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA0RD_1LC1RC_---1RF_0RC0RG_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LG_1RD0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RG_1LD0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_22 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF1LG_---1RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF1RG_---1LC_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_23 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_1LC1LF_1RC1RG_0RE1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_1RC1RF_1LC1LG_0LE1RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3756_24 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LA1LD_0LC0RF_1RD0RA_0RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RA1RD_0RC0LF_1LD0LA_0LG1LB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
