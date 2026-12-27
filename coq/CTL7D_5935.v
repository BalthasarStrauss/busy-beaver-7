(* CTL7D_5935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_00 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD---_1LE1RF_0LE1RD_1LF0RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0RD---_1RE1LF_0RE1LD_1RF0LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_01 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0LA---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0RA---_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_02 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RC---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0LC---_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0RF1LF_0LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_0RB1LC_0LF1RF_0RG1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0RF_---0RA_0LA1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_0RE0LF_---0LA_0RA1RG_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RB0RE_0RA1RF_0RG1RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LB1RD_0LB1RC_1RF0LF_0LA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1RB1LD_0RB1LC_1LF0RF_0RA1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LC_0RA1RC_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RC---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_0LC---_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_09 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RC---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_0LC---_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_10 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LD1LC_0RE0LA_1LD1RF_0RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RD1RC_0LE0RA_1RD1LF_0LA1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA1LD_1RE0LF_1LF1RD_0RD1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RA1RD_1LE0RF_1RF1LD_0LD1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_12 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE1LD_1LB0LD_0RA1LG_0RD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE1RD_1RB0RD_0LA1RG_0LD1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RG1LD_0LE0LA_1RF0LC_1RB---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LG1RD_0RE0RA_1LF0RC_1LB---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LF1LD_0LE1LG_1LC0RA_0RA---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RF1RD_0RE1RG_1RC0LA_0LA---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5935_15 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RG1LD_1RE0LF_1LF1RD_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LG1RD_1LE0RF_1RF1LD_1LA0RF_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_16 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0RB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_0LD0RB_1RE1LD_1RC1RF_0LB0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_17 : ~halts (TM_from_str "1RB0RC_1LB0RC_---1RD_1LE0RD_1LG1LF_1RD0LC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_---1LD_1RE0LD_1RG1RF_1LD0RC_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_18 : ~halts (TM_from_str "1RB0RC_1LC---_0RE1RD_1LF1RC_1RD---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LE1LD_1RF1LC_1LD---_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_19 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LC1LD_1LE0LD_0RB1RE_1RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RC1RD_1RE0RD_0LB1LE_1LG0RF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_20 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD1LC_0RE1LD_1RB1RG_1RE1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD1RC_0LE1RD_1LB1LG_1LE1LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_21 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LD_1LE0LG_0RF1LA_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1RD_1RE0RG_0LF1RA_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_22 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RE_1LA---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LE_1RA---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_23 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE1LF_1LF0RB_0LE0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE1RF_1RF0LB_0RE0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5935_24 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD0RF_1LG0LE_0LD1RB_1LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RD0LF_1RG0RE_0RD1LB_1RC0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
