(* CTL7D_389.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 389) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LG_1LE0LE_1LA1LC_0RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RG_1RE0RE_1RA1RC_0LA0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LG_1LE1LF_1LA1LC_0RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RG_1RE1RF_1RA1RC_0LA0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1LE---_1LA1LF_0RA0LG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1RE---_1RA1RF_0LA0RG_0LE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_1LA1LE_1LD1RG_1LF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RC0LD_1RA1RE_1RD1LG_1RF0LA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0LA1RE_1LG1LF_1LE0RB_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0RA1LE_1RG1RF_1RE0LB_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RB1LE_1LA0LE_0RE0RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LB1RE_1RA0RE_0LE0LG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RG1LE_1LA0LE_0RE0RD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LG1RE_1RA0RE_0LE0LD_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RG1LE_1LA0LE_0RE0RD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LG1RE_1RA0RE_0LE0LD_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LA1LA_1LA0LA_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RA1RA_1RA0RA_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LA1LA_1RC0LD_0RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RA1RA_1LC0RD_0LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LE1LD_1LA1LF_0RA0LG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RE1RD_1RA1RF_0LA0RG_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LE1RE_0LG1LF_1LE0RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RE1LE_0RG1RF_1RE0LB_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_15 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RB1LC_0LC1LG_1RD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_0LB1RC_0RC1RG_1LD0RE_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LA_1RE0RA_1LC0RG_---1RD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RA_1LE0LA_1RC0LG_---1LD_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LC_0LE0LD_1RE0RF_0LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RC_0RE0RD_1LE0LF_0RG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_389_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_1RA1LE_1RG0LD_1LA1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LA_1LA1RE_1LG0RD_1RA1LB_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_---1LE_1LG1LA_0RB0RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LG_---1RE_1RG1RA_0LB0LA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LB_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RB_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LD0LA_0LC0LB_0RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RD0RA_0RC0RB_0LB1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_23 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_389_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
