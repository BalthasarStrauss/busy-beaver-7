(* CTL7D_6617.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6617) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_0LE0RC_1LB0LC_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_0RE0LC_1RB0RC_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE1LG_0LC1LE_0RA0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE1RG_0RC1RE_0LA0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_02 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_1RC0LE_1RD0LD_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LF_1LC0RE_1LD0RD_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_03 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1RC0LE_1RB0LD_1LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1LC0RE_1LB0RD_1RG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_04 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RC_1RE1RA_1LF1RC_0LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LC_1LE1LA_1RF1LC_0RA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6617_05 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD1LF_---0LE_1LA0RB_1LG0LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LE_1RD1RF_---0RE_1RA0LB_1RG0RF_1LA0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_06 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0LF1LE_0RG1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0RF1RE_0LG1RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_07 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_0RA1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_0LA1RD_1RA1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RD_0LE0RF_1RC0LD_0LB0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LD_0RE0LF_1LC0RD_0RB0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_09 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RD1LB_1LA0RF_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LD1RB_1RA0LF_1LA---_1RD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_10 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RF1RD_1LB0RG_0LB0RC_0RA1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LF1LD_1RB0LG_0RB0LC_0LA1RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6617_11 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RE0LD_1LC0LF_0RF0RB_1RD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1LE0RD_1RC0RF_0LF0LB_1LD0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6617_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG0RF_---0LC_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG0LF_---0RC_0RC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_14 : ~halts (TM_from_str "1RB1RD_1LC1LB_0LF1LD_0RE0LC_---1RF_1RB1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0RF1RD_0LE0RC_---1LF_1LB1LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_15 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1LB_0RA0LE_0RD0RF_1LG---_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA1RB_0LA0RE_0LD0LF_1RG---_0RG0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_16 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1LB_1RA---_0RF0LC_1LB0RD_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD1RB_1LA---_0LF0RC_1RB0LD_0RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_17 : ~halts (TM_from_str "1RB1RE_0LC0RB_0LD1LC_1RE1LF_1RA0RA_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LB_0RD1RC_1LE1RF_1LA0LA_1LC0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6617_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LB1LA_0RG0LC_1RF1LE_---0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RB1RA_0LG0RC_1LF1RE_---0RC_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6617_19 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0LE_1LB0LB_1RD0RF_1RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD0RE_1RB0RB_1LD0LF_1LG---_0LE1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_20 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RD_1RA1LE_1RF0LB_---0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0LD_1LA1RE_1LF0RB_---0LD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_21 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD1RG_0LE1LE_0RA0LF_0RE0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LE_1RD1LG_0RE1RE_0LA0RF_0LE0RC_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LF_0LE1LD_0LF0RF_1RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RF_0RE1RD_0RF0LF_1LA0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6617_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD---_1LE1RF_0RB1LF_1LG0RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD---_1RE1LF_0LB1RF_1RG0LA_1RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6617_24 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD0LB_1LC1LE_0RE0RA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LD0RB_1RC1RE_0LE0LA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
