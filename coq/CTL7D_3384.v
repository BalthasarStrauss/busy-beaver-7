(* CTL7D_3384.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3384) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RB1LD_1RE0LF_1LF1RC_---1LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LB1RD_1LE0RF_1RF1LC_---1RG_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LF1LD_1LE0LA_1LA---_1RB0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RF1RD_1RE0RA_1RA---_1LB0LG_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_02 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RF_0LE0RG_1RF1LE_1LD1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LF_0RE0LG_1LF1RE_1RD1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_03 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RB_1LA0LE_1RF0LD_1RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LB_1RA0RE_1LF0RD_1LG---_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_04 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LG_1RB0LE_1LC0RF_1LC0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RG_1LB0RE_1RC0LF_1RC0RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_05 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0LF_0LA0RE_---1LC_0RD1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0RF_0RA0LE_---1RC_0LD1LA_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_06 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RF_1LB0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LF_1RB0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_07 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD---_0LE1RA_1LF1LE_0RA0LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD---_0RE1LA_1RF1RE_0LA0RG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_08 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RF_1RE0LE_1RB0LD_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0LF_1LE0RE_1LB0RD_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LA_1RE0RE_1LC0RA_0LD0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RA_1LE0LE_1RC0LA_0RD0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LC0RG_0LG0RF_---1RD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RA1RD_1RC0LG_0RG0LF_---1LD_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_11 : ~halts (TM_from_str "1RB0LC_0LC1RE_---0LD_1LA1LD_1RF0LE_1RG1LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_---0RD_1RA1RD_1LF0RE_1LG1RC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_12 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_0LG0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_0RG0RC_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_13 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_0LG1RD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_0RG1LD_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_14 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG1LB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG1RB_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_15 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_1LE1LD_0RG0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_1RE1RD_0LG0RF_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_16 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD1LF_1LE0RE_1RA0LB_1RD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD1RF_1RE0LE_1LA0RB_1LD0RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3384_17 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1LF_0RD1LE_1LB0LA_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1RF_0LD1RE_1RB0RA_1LF1LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_18 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1LC_0RG1RE_0RG1RF_1LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA1RC_0LG1LE_0LG1LF_1RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_19 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LD_1LA1LC_1RF0RA_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RD_1RA1RC_1LF0LA_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_20 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LB1LA_---0RF_0LA1LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RB1RA_---0LF_0RA1RF_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_21 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RG_1LE0LD_0RF0LC_1RE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LG_1RE0RD_0LF0RC_1LE1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_22 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG0LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG0RD_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3384_23 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG1LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG1RC_0LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3384_24 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1LA_1RA1RD_0RG1RF_1RE---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD1RA_1LA1LD_0LG1LF_1LE---_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
