(* CTL7D_050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 50) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1LE1LD_1RF0LG_0RA1RF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA---_1RE1RD_1LF0RG_0LA1LF_1LE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_0LE0RD_1LF1LA_1LE1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD---_0RE0LD_1RF1RA_1RE1RD_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LE_0RF0LC_1RA0LA_0RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RE_0LF0RC_1LA0RA_0LA0RE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RG_---0LE_1LB0LF_1LA1LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LG_---0RE_1RB0RF_1RA1RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LB_0LA0LC_1LG0RF_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0RB_0RA0RC_1RG0LF_0LA1LF_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_---1LA_0RF0LA_1LG0RC_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_---1RA_0LF0RA_1RG0LC_1RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_1RE1LA_1RF0LA_1LG0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_1LE1RA_1LF0RA_1RG0LC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1LC_1LC0RE_1RD0RF_1LG1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1RC_1RC0LE_1LD0LF_1RG1LF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RE_1RE0LG_1RF1LB_1LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LE_1LE0RG_1LF1RB_1RA0LA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0RG_0LE1LD_1LA1RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_0RA0LG_0RE1RD_1RA1LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RG_1LA1LE_0LA1RF_---0RC_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD1LG_1RA1RE_0RA1LF_---0LC_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA1RF_1RF1RE_1LA---_1RG0RC_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA1LF_1LF1LE_1RA---_1LG0LC_0LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RE_1LD1LE_1LG1RF_---0RA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD0LE_1RD1RE_1RG1LF_---0LA_1LB1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0LG_---0LE_1LF0LA_0LG0LE_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0RG_---0RE_1RF0RA_0RG0RE_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0LG_0LF0LE_1LD0LA_0RG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0RG_0RF0RE_1RD0RA_0LG---_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0LG_0RB0LE_0RG0LF_1LE0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0RG_0LB0RE_0LG0RF_1RE0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_16 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_0RF0LE_1LC0RD_1LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA1LC_0LF0RE_1RC0LD_1RE1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_17 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD---_1RG0LE_0LF1LE_0RG1LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD---_1LG0RE_0RF1RE_0LG1RD_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RB_1LC1LD_1LA1RF_1LC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA0LB_1RC1RD_1RA1LF_1RC0LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1LD_0LE1RF_1RG0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA---_1RA1RD_0RE1LF_1LG0RF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1LD_1RG1RF_1RG0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA---_1RA1RD_1LG1LF_1LG0RF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_0LG1LC_0LE1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_0RG1RC_0RE1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0LG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0RG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RE1LC_1RG0RF_1RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_1LE1RC_1LG0LF_1LG---_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_1RG0RF_1RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_1LF1RC_1LG0LF_1LG---_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
