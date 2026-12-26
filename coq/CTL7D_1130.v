(* CTL7D_1130.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1130) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0LC_0RG1LA_1LF1LG_0RC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0RC_0LG1RA_1RF1RG_0LC---_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0RA_0LA1LD_1RC1LF_---1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0LA_0RA1RD_1LC1RF_---1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0RD_1RF0LA_1RC1LA_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0LD_1LF0RA_1LC1RA_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_0RD0RB_1LE1LB_0LA1LF_1LA---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0LD0LB_1RE1RB_0RA1RF_1RA---_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_0RD0RB_1LE1LB_0LA1LF_1LA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0LD0LB_1RE1RB_0RA1RF_1RA---_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_0RD0RB_1LE1LB_0LA1LF_1LB---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0LD0LB_1RE1RB_0RA1RF_1RB---_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_1LE1LD_1RF0LC_1RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_1RE1RD_1LF0RC_1LC0LA_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD---_1RE0RB_1LF0LB_0LG0RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD---_1LE0LB_1RF0RB_0RG0LA_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD---_1RE0RB_1LF0LB_0LG1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD---_1LE0LB_1RF0RB_0RG1RF_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1130_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RB_1RE---_0RF0RA_1LG1LD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0LB_1LE---_0LF0LA_1RG1RD_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RF_0LA0RB_---1LF_0LB0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0LF_0RA0LB_---1RF_0RB0RA_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_15 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_0LA1LD_1LA0LF_---0RG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LB_0RA1RD_1RA0RF_---0LG_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_16 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_0LA0RB_---1LF_0LB0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LC_0RA0LB_---1RF_0RB0RA_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_17 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_1LA0RB_---0LF_0LA0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LC_1RA0LB_---0RF_0RA0RA_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_18 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LC1RD_1LA0RF_0RG0LA_0LA0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RC1LD_1RA0LF_0LG0RA_0RA0LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RG0LF_0LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LG0RF_0RG1LF_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1130_20 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_1LF0RE_1RD1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_1RF0LE_1LD1LE_0RG0RF_---1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_21 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0LE_1RG1RA_1RF0LC_0LE---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0RE_1LG1LA_1LF0RC_0RE---_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_22 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0LF_1RG1RA_---0LC_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0RF_1LG1LA_---0RC_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_1LA1RA_1LF0LA_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LF_1RA1LA_1RF0RA_1LG0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1130_24 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0RE---_1RF0RB_1LG0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_0LE---_1LF0LB_1RG0RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
