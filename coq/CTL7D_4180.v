(* CTL7D_4180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LE1LD_1LB1LG_1RF1LE_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RE1RD_1RB1RG_1LF1RE_0LA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_01 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LA0RD_1RC1LD_0LB0LG_1LE---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RA0LD_1LC1RD_0RB0RG_1RE---_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0RD0LA_1RE0LF_1LB0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LC_0LD0RA_1LE0RF_1RB0RG_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4180_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_0RE1LD_1RA0LF_0LE0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LG_0LE1RD_1LA0RF_0RE0LG_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_04 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LF_1LB0RA_0RC1LA_1RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RF_1RB0LA_0LC1RA_1LB1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_05 : ~halts (TM_from_str "1RB1LE_1RC0LB_0RD1RF_0LD0RE_1RF1LA_1RG---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0LD1LF_0RD0LE_1LF1RA_1LG---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_06 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0RG_1LE0RE_1RF1LA_1RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD0LG_1RE0LE_1LF1RA_1LA0LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_07 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RB_1LA---_1LA1RF_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LB_1RA---_1RA1LF_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0LG_0RF1LA_0LC1LF_1RA0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0RD0RG_0LF1RA_0RC1RF_1LA0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD1RC_1LE1LG_1LA0LD_---0RB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0LD1LC_1RE1RG_1RA0RD_---0LB_0RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD1RF_1RF1LA_1LD1LG_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD1LF_1LF1RA_1RD1RG_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RA_0LG0LA_1LF0LD_0RD---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LA_0RG0RA_1RF0RD_0LD---_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1LA0LA_0LF1LD_0LC0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_1RA0RA_0RF1RD_0RC0RF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_13 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RF_0LA0LE_1LD1LA_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RB0LF_0RA0RE_1RD1RA_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RD_1RC1RE_1RC1LA_---0LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LD_1LC1LE_1LC1RA_---0RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_15 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_1LA0LD_1RD1LA_---1LG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LG_1RA0RD_1LD1RA_---1RG_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_16 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RG_0RD1LA_1RF0RB_---0RE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_0RD0LG_0LD1RA_1LF0LB_---0LE_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_17 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE1LA_0LA0LD_0RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE1RA_0RA0RD_0LG1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_18 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LC_1LA---_1RB0LA_0LC1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0RC_1RA---_1LB0RA_0RC1LG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_19 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RE_1LA1LA_1RF0LD_1RC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LE_1RA1RA_1LF0RD_1LC0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4180_20 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RF_1LE0LD_1LF1LD_0RB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LF_1RE0RD_1RF1RD_0LB0RA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_21 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LC1LA_1RE0LG_1RC0RE_1LD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RC1RA_1LE0RG_1LC0LE_1RD1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_22 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD1RC_0LE1LD_1RA0LA_0LG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_1RD1LC_0RE1RD_1LA0RA_0RG0LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_23 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LG_0RE1RF_1LD1LE_0LA1RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RG_0LE1LF_1RD1RE_0RA1LC_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4180_24 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LB_1RE1LD_1LA1LG_1LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RB_1LE1RD_1RA1RG_1RD1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
