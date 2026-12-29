(* CTL7D_6367.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6367) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_00 : ~halts (TM_from_str "1RB---_0LC0RF_1LA1LD_0LE1RF_0LC1LG_1RD0RC_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RA1RD_0RE1LF_0RC1RG_1LD0LC_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RG_1LC0LA_0RB1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LG_1RC0RA_0LB1LG_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_02 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RG_1LE0RG_1LC0RF_0LA1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LG_1RE0LG_1RC0LF_0RA1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LG1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0LC_1RE0RF_0LB0RF_1RG1RA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6367_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LB1RD_0RE1RC_1LF0RD_0LG0LB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RB1LD_0LE1LC_1RF0LD_0RG0RB_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_05 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1LE0LD_1RC0LF_1LD0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1RE0RD_1LC0RF_1RD0RG_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_06 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LA_1LF0RE_1LF1RE_0LG1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LD1RA_1RF0LE_1RF1LE_0RG1RB_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_07 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LB_0RA1RD_0RC0LF_0LG1LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD1RB_0LA1LD_0LC0RF_0RG1RG_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LE0RC_1LF0RG_0LC0RB_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RE0LC_1RF0LG_0RC0LB_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_09 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1RD_0RB0RD_1LF0RD_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1LD_0LB0LD_1RF0LD_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_10 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LD_0RE1LE_1RG0LF_0RA0LC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1RD_0LE1RE_1LG0RF_0LA0RC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LG_0RA0LC_0RB1RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RG_0LA0RC_0LB1LF_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_12 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RA_0RC0LE_1RA0LF_1RG0LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LA_0LC0RE_1LA0RF_1LG0RD_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_0LG1LE_0RF0LB_1RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_0RG1RE_0LF0RB_1LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_14 : ~halts (TM_from_str "1RB---_1RC0LF_1LC1LD_1RB1RE_0RB0RE_1LC0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RC1RD_1LB1LE_0LB0LE_1RC0RG_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_15 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LG_0RE0LG_0LF1RA_1LF0LE_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1RG_0LE0RG_0RF1LA_1RF0RE_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_16 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_1LF1LE_0LG0LA_0LD0RB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_1RF1RE_0RG0RA_0RD0LB_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_17 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA1LE_1RF1LG_0RB0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA1RE_1LF1RG_0LB0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_18 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD1LA_0RE1RG_1LF0LA_0LE---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0LD1RA_0LE1LG_1RF0RA_0RE---_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_19 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD0RC_0LE---_1LF0LF_0RB0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD0LC_0RE---_1RF0RF_0LB0RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_20 : ~halts (TM_from_str "1RB0LB_1LC1RA_---1RD_1LF0RE_1RD1RE_1LA0LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_---1LD_1RF0LE_1LD1LE_1RA0RG_0RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_21 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE0RF_0LB0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_22 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0LE_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0RE_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_23 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA0RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6367_24 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD0LE_1RA0RE_0RF0LA_0RG---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD0RE_1LA0LE_0LF0RA_0LG---_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
