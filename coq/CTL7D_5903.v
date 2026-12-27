(* CTL7D_5903.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5903) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_00 : ~halts (TM_from_str "1RB1RD_0RC1RA_0RD1RC_1LE---_1LF0LG_1LC0LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0LD1LC_1RE---_1RF0RG_1RC0RA_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_01 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RF1RA_1LE0RE_1RB1LB_---0RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LF1LA_1RE0LE_1LB1RB_---0LG_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_02 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LC1RA_0RE0RB_0RF---_1LG0RD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RC1LA_0LE0LB_0LF---_1RG0LD_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1RE---_1LF0RG_1LE0LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1LE---_1RF0LG_1RE0RE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE0LB_1LE0RA_0RG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE0RB_1RE0LA_0LG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_05 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC1RA_1RE0RB_1LF---_1LG0RB_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC1LA_1LE0LB_1RF---_1RG0LB_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_06 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA1LA_---1RE_0RD1RF_1RC0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA1RA_---1LE_0LD1LF_1LC0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_1LF0RA_---0LF_1RC1LG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_1RF0LA_---0RF_1LC1RG_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA0RD_1RA1LE_1LF0LC_1LC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RA0LD_1LA1RE_1RF0RC_1RC0RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_09 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LG0RA_1LE1RA_0RC0LF_0LE0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RG0LA_1RE1LA_0LC0RF_0RE0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_10 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_1RD0LF_0RB0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_1LD0RF_0LB0LG_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_11 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE---_0RF0LF_0RB1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA0LC_1RE---_0LF0RF_0LB1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_12 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RB_0RA1LE_0LD0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1LB_0LA1RE_0RD0RF_1RB0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_13 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1LD1RG_1RE1LD_---1RF_0LD0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LC1RA_1LE0LD_1RB0LD_0RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RC1LA_1RE0RD_1LB0RD_0LG---_0RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_15 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_1RA0LE_0RB0LC_0RG---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RE_1LA0RE_0LB0RC_0LG---_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_16 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LG1LD_1LE0LB_0RF0RE_1LB1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_1RG1RD_1RE0RB_0LF0LE_1RB1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_17 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LF1RD_0RE---_1LC0RD_1LG1LA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LB_0RF1LD_0LE---_1RC0LD_1RG1RA_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5903_18 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RD1LD_1RE0LF_1RA1RE_---0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LD1RD_1LE0RF_1LA1LE_---0RG_0RD0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5903_19 : ~halts (TM_from_str "1RB1RE_0LC1RD_0RD1LC_---0RE_1LF1RA_0RA1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_0LD1RC_---0LE_1RF1LA_0LA1RG_0RF0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_20 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LA0LF_1RB1LD_0RF1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RA0RF_1LB1RD_0LF1RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0RA0LF_1LD1RA_0LF0LD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_0LA0RF_1RD1LA_0RF0RD_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5903_22 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LA0LD_0RE1LF_1RA1RG_1RB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RA0RD_0LE1RF_1LA1LG_1LB0RC_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_0LF1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_0RF1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5903_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RG0LD_0LE0LC_0RF1LD_0RB---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LG0RD_0RE0RC_0LF1RD_0LB---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
