(* CTL7D_6399.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6399) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_00 : ~halts (TM_from_str "1RB0RD_0RC1LE_0RD---_0RE0RB_0RF1LA_1LG0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0LD---_0LE0LB_0LF1RA_1RG0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RB1LF_1RG0RD_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LB1RF_1LG0LD_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_02 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LF1LG_0RG0RD_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RF1RG_0LG0LD_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_1LE1LF_1RA1LB_0LB---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_1RE1RF_1LA1RB_0RB---_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LF0LD_0RA0LC_1RA0RG_1LG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RF0RD_0LA0RC_1LA0LG_1RG---_0RA0RA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_05 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD---_0RE0RB_0RF1LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD---_0LE0LB_0LF1RA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD0LG_1LA---_0RB1LF_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD0RG_1RA---_0LB1RF_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_07 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD0LE_1RA1RG_1LB0LF_0RC---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_0LD0RE_1LA1LG_1RB0RF_0LC---_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_08 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LC_1RA1RD_0RF0RG_1LB---_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RC_1LA1LD_0LF0LG_1RB---_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RF1LD_0RB1LE_0LF0LC_0RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LF1RD_0LB1RE_0RF0RC_0LA0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1RC1LE_0RA0LF_1LG1LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1LC1RE_0LA0RF_1RG1RB_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_0RB1RF_1LA0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_0LB1LF_1RA0RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6399_12 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RE_0LE1LE_1RA1LD_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LE_0RE1RE_1LA1RD_1LG1LC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LA_0RB---_0RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RA_0LB---_0LG0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB1LD_1LE0LA_1RA0LB_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB1RD_1RE0RA_1LA0RB_1LG0RD_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_1LE1LG_1LF1LG_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_1RE1RG_1RF1RG_1RA0LA_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_16 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_0RA0LE_1LF0LD_1LA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LA_0LA0RE_1RF0RD_1RA0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6399_17 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LF_0RB0LE_0LF0LD_0RA1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RF_0LB0RE_0RF0RD_0LA1RA_1LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_18 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_1LE0LD_1RF1LD_1RA0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_1RE0RD_1LF1RD_1LA0LA_---1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_19 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_1LE0LB_---1LF_0LA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_1RE0RB_---1RF_0RA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_20 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA---_1LD1RB_0RF1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF0RD_1RA---_1RD1LB_0LF1LG_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_22 : ~halts (TM_from_str "1RB1LB_1RC0LD_0RD1LG_0RE0RC_1LF---_0LF1RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0LD1RG_0LE0LC_1RF---_0RF1LB_0RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_23 : ~halts (TM_from_str "1RB1LC_0RC0LF_0RD0RG_1LD0LE_1RA1RE_1LF1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_0LD0LG_1RD0RE_1LA1LE_1RF1LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6399_24 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0LF_1RD0LE_0LF0RA_0RD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0RF_1LD0RE_0RF0LA_0LD0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
