(* CTL7D_301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_301_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1RD_1LE1LD_0RB0LC_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1LD_1RE1RD_0LB0RC_1LB0LG_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_0RC0RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_0LC0LE_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1RE1LD_0RB1LG_1RA0RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LC0RD_1LE1RD_0LB1RG_1LA0LG_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_0LE0LE_1RF1LG_0RB0RD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0RD_0RE0RE_1LF1RG_0LB0LD_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_0LE1RA_0RG0RD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_0RE1LA_0LG0LD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_0RE0LG_0RG1LA_1RA0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_0LE0RG_0LG1RA_1LA0RG_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA0LG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA0RG_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_0LE0LC_1LC1LE_1RF0RB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_0RE0RC_1RC1RE_1LF0LB_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF0RB_1RE0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF0LB_1LE0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF1LC_1RF1LB_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF1RC_1LF1RB_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RF1LC_1RF0RB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LF1RC_1LF0LB_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0LF_0LB0LE_0RB1RF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0RF_0RB0RE_0LB1LF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RF_0LB0LE_1LC1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LF_0RB0RE_1RC1LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_14 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RG_1LE0LD_1LF1LE_0LA0RC_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LG_1RE0RD_1RF1RE_0RA0LC_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_15 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE1RC_0LF0RG_1LB0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE1LC_0RF0LG_1RB0RC_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_16 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RB_1LF0RE_1LC0LF_1RG1LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LB_1RF0LE_1RC0RF_1LG1RE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_17 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LF0LE_0LC1LB_1RC0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1RF0RE_0RC1RB_1LC0RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_18 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_0RF0LE_1LF1LD_0LA0RC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_0LF0RE_1RF1RD_0RA0LC_1LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_19 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LB_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RB_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_20 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RF_1LE1RC_1LB0LB_1LG1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LF_1RE1LC_1RB0RB_1RG1LG_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RA0LG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LA0RG_1LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RG1LB_1RF0LB_0LF0LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LG1RB_1LF0RB_0RF0RG_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_23 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LG_1RE1RC_1LF0LC_1LB1LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RG_1LE1LC_1RF0RC_1RB1RG_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_24 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1LE0RE_0LF0RF_1RA1LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1RE0LE_0RF0LF_1LA1RG_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
