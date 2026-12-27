(* CTL7D_3503.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3503) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3503_00 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LF0LD_1LA---_1LB1LB_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RF0RD_1RA---_1RB1RB_1LG1LA_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LE1RD_0RA1LE_1RF0LB_1LA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0RE1LD_0LA1RE_1LF0RB_1RA0LC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_02 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LE1RD_0RA1LE_1LF0LB_1RC---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0RE1LD_0LA1RE_1RF0RB_1LC---_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_03 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RE0RD_1LA1LA_1LF0RG_1LD---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LE0LD_1RA1RA_1RF0LG_1RD---_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LA1LA_0RF1LE_1LB0LC_---1RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RA1RA_0LF1RE_1RB0RC_---1LB_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0LD_0RE0RE_1LB1RA_1RD0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RF0RD_0LE0LE_1RB1LA_1LD0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RA_1LA1RE_0RF---_1LD0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LA_1RA1LE_0LF---_1RD0LG_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_1RE0LD_0LF1RB_---1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_1LE0RD_0RF1LB_---1RC_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_1LE1RA_1RB1LF_1LG1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_1RE1LA_1LB1RF_1RG1LF_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RD_1LA1LC_---1RF_1RA0RA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LD_1RA1RC_---1LF_1LA0LA_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1RE0LC_0LD0LB_1RA---_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1LE0RC_0RD0RB_1LA---_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RG_0LA0LE_1LC1RF_0RC---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LG_0RA0RE_1RC1LF_0LC---_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD0RA_0RA0LE_1LB0LF_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD0LA_0LA0RE_1RB0RF_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LA0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RA0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_16 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD---_1RC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD---_1LC1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_17 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_0LE1LE_1RC1LB_1RA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LF1RD_0RE1RE_1LC1RB_1LA0RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_18 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LC_1RA0LE_0RF1LF_0LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RD0RC_1LA0RE_0LF1RF_0RG0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_19 : ~halts (TM_from_str "1RB0RA_1RC0LC_1RD0LE_1LB0RF_1RG0LF_1RE1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1LD0RE_1RB0LF_1LG0RF_1LE1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_20 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD1LG_1LD1LB_1LF0RC_1RA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_0RD1RG_1RD1RB_1RF0LC_1LA---_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_21 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0LB_1RE0LC_0LG0RF_1RA---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD0RB_1LE0RC_0RG0LF_1LA---_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3503_22 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RF_1LF1LE_0LD1LD_1LA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_0RD0LF_1RF1RE_0RD1RD_1RA0RD_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_23 : ~halts (TM_from_str "1RB0RB_0LC0LB_1LD1LC_0RE0LB_1RF1RE_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_1RD1RC_0LE0RB_1LF1LE_1LG1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3503_24 : ~halts (TM_from_str "1RB0RB_0LC1LF_0RD1LB_1RE1RC_---1RA_1LD1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_0LD1RB_1LE1LC_---1LA_1RD1LG_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
