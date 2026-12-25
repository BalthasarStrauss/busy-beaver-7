(* CTL7D_1075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1075) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_00 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LE_1LC1RG_1RF0LC_1RA---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RE_1RC1LG_1LF0RC_1LA---_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_01 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_0LE0LA_0LA0LF_1LC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_0RE0RA_0RA0RF_1RC---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_02 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_0LE0LA_0LA0LF_1LC---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_0RE0RA_0RA0RF_1RC---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_03 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_0LE0RD_0LA0LF_1LC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_0RE0LD_0RA0RF_1RC---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_1LB0LA_0LA0LF_1LC---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_1RB0RA_0RA0RF_1RC---_0LA0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LC0LD_1RA1LD_1RC0LA_1RG1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0RC0RD_1LA1RD_1LC0RA_1LG1LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LC0LD_1RA1LD_1RF0LA_1RG1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0RC0RD_1LA1RD_1LF0RA_1LG1LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD1LA_1LD1RA_1RG0LA_0RG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD1RA_1RD1LA_1LG0RA_0LG1RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD---_1LE0LE_1RB0LD_1RB1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD---_1RE0RE_1LB0RD_1LB1LG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE0LA_1LA1LC_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE0RA_1RA1RC_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1RE_1LA1LC_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1LE_1RA1RC_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1RE_1LA1LC_1RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1LE_1RA1RC_1LG1LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1RE_1LA1LC_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1LE_1RA1RC_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LC_1LA1RG_0LF0LA_0RD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RC_1RA1LG_0RF0RA_0LD0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_1LA0LA_0LD0LD_0LA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LD_1RA0RA_0RD0RD_0RA1LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_15 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RE_1LA---_0RC1LF_1LD0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LE_1RA---_0LC1RF_1RD0RG_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_16 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RE_1LA---_0RF1LF_1LD0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LE_1RA---_0LF1RF_1RD0RG_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RE_1RA0LE_0RF1LF_1LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LE_1LA0RE_0LF1RF_1RG0RD_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RF_0LE1LE_1RA0LD_1RG---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LF_0RE1RE_1LA0RD_1LG---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LA_0LE0LG_1RF0LC_1RB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RA_0RE0RG_1LF0RC_1LB0RE_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LG_1LE0RA_1RB0LC_0RF1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RG_1RE0LA_1LB0RC_0LF1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LG_1LE1LC_1RB0LC_0RF1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RG_1RE1RC_1LB0RC_0LF1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1075_22 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0RE1LG_1LF0LD_0LA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0LE1RG_1RF0RD_0RA1LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LE_0LA0LF_0RG1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RE_0RA0RF_0LG1LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1075_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LE_0LA0LF_1RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RE_0RA0RF_1LG1LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
