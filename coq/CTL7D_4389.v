(* CTL7D_4389.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4389) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RE_0LE1LG_1LA1RF_1LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LE_0RE1RG_1RA1LF_1RA---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RE_0LE1LG_1LA1RF_1LA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LE_0RE1RG_1RA1LF_1RA---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RF_0LE1LG_1LA1RF_1LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LF_0RE1RG_1RA1LF_1RA---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RF_0LE1LG_1LA1RF_1LA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LF_0RE1RG_1RA1LF_1RA---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_0LE1LF_1LA1RE_0LB0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_0RE1RF_1RA1LE_0RB0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_0LE1LF_1LA1RE_0LF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_0RE1RF_1RA1LE_0RF0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LA1RE_0LF1RG_1LD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LB_1RA1LE_0RF1LG_1RD1RF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RF_1LA1LE_0LC1LE_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LF_1RA1RE_0RC1RE_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RG_0LE1LF_1LA1RE_0LB0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LG_0RE1RF_1RA1LE_0RB0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RG_0LE1LF_1LA1RE_0LF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LG_0RE1RF_1RA1LE_0RF0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_10 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LD0RA_1LE1RD_1LA0LF_1LG1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_0RD0LA_1RE1LD_1RA0RF_1RG1RF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1RF_1RC1LE_1LA1LD_---0RE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0RD1LF_1LC1RE_1RA1RD_---0LE_0LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RA_1LE0LC_1LF1LE_1LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD1LA_1RE0RC_1RF1RE_1RC0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_13 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_0RG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_0LG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RG_0LE1LF_1LA1RE_0LF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1LG_0RE1RF_1RA1LE_0RF0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_15 : ~halts (TM_from_str "1RB0LE_0LC0RG_---0RD_1LE0RE_1LF1LD_1LA1RF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_---0LD_1RE0LE_1RF1RD_1RA1LF_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_16 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1LE0LG_1RF0LD_1RA0RE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RA_1RE0RG_1LF0RD_1LA0LE_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_17 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LC0RF_1LD1LE_0LE0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RC0LF_1RD1RE_0RE0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_18 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_1LE0RE_1LF1LD_1LA1RF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---0RD_1RE0LE_1RF1RD_1RA1LF_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RA_1LE1LD_1LA1RF_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LA_1RE1RD_1RA1LF_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LA_1LE1LD_1LA1RF_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RA_1RE1RD_1RA1LF_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_21 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RG_0RE1RA_1RC1LF_1LA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LG_0LE1LA_1LC1RF_1RA1RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4389_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LE---_0LF1LE_1LB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LB_1RE---_0RF1RE_1RB0LG_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_23 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE1RA_0LD0LC_0LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE1LA_0RD0RC_0RG0RE_1RE1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4389_24 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RD1LC_0RA1RE_1LA0RC_0LA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LF_1LD1RC_0LA1LE_1RA0LC_0RA0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
