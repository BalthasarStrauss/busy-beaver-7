(* CTL7D_5892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_00 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RF_0RE---_1LF1LA_1LG0RC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0LF_0LE---_1RF1RA_1RG0LC_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5892_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RG_1RE1LD_1RB1LF_1RD0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0LG_1LE1RD_1LB1RF_1LD0RF_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_02 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0LB_0LG0LE_0LD0RF_1RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0RB_0RG0RE_0RD0LF_1LA---_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_03 : ~halts (TM_from_str "1RB0RC_0LA0LA_0RD---_0RE1RD_1LF0LE_1LG0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RA_0LD---_0LE1LD_1RF0RE_1RG0RA_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5892_04 : ~halts (TM_from_str "1RB0RC_0LA1RB_1RD1RF_1LE1LD_0RA0LD_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LB_1LD1LF_1RE1RD_0LA0RD_0LG1LA_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_05 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_0LD0RB_1RE1LD_1RC1RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_06 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LD1RC_0RF1LB_0LB1LC_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1RD1LC_0LF1RB_0RB1RC_1LB1LG_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5892_07 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RG0LD_1LE1RE_1RD0LF_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LG0RD_1RE1LE_1LD0RF_0LG1RF_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_08 : ~halts (TM_from_str "1RB0RC_1LB1RC_1LE1RD_1RC0RD_1LF1LC_0LG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_1RE1LD_1LC0LD_1RF1RC_0RG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_09 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RF0RD_1LE1RD_0LA1LB_---0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0LF0LD_1RE1LD_0RA1RB_---0RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_10 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LD_1RE0RA_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD0RD_1LE0LA_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_11 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_1LE0RD_1LF1RD_0LC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD1LA_1RE0LD_1RF1LD_0RC1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_12 : ~halts (TM_from_str "1RB0RD_0LC0RC_1LD1RC_0RA1LE_1LA1LF_1LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_1RD1LC_0LA1RE_1RA1RF_1RG0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_13 : ~halts (TM_from_str "1RB0RD_0LC1RA_---1LD_0RB0LE_1LF1LE_0LA0LG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_---1RD_0LB0RE_1RF1RE_0RA0RG_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_0RD0LG_1RE1LF_1LA---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_0LD0RG_1LE1RF_1RA---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_15 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_0RF0RF_1LG0RD_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_0LF0LF_1RG0LD_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_16 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0LD_0RF0RG_0RB1LD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0RD_0LF0LG_0LB1RD_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_17 : ~halts (TM_from_str "1RB0RD_1LC---_0RD0LD_0RB1RE_1LF1RD_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LD0RD_0LB1LE_1RF1LD_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_18 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LC0LA_1RE1LD_1RF1RB_0LD0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_19 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LC1RA_1RE0RF_1LA---_0RB0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0RC1LA_1LE0LF_1RA---_0LB0LG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_20 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RG0LD_1LE1LF_1RA1LB_0LB---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LG0RD_1RE1RF_1LA1RB_0RB---_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_21 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE1RA_0LC1RD_0LC1LF_1LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE1LA_0RC1LD_0RC1RF_1RG1RB_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_22 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LB1RD_0RF0RE_0RB0RA_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_1RB1LD_0LF0LE_0LB0LA_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_23 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LB1RA_0RB---_0RF1LC_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RB1LA_0LB---_0LF1RC_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5892_24 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1RE---_1LF1LE_1LF0RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1LE---_1RF1RE_1RF0LG_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
