(* CTL7D_3888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3888_00 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1RG_1RB1LE_0LC0LF_0RE1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1LG_1LB1RE_0RC0RF_0LE1LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3888_01 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RG_0RE0LE_1RA0LF_0LD0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LG_0LE0RE_1LA0RF_0RD0RB_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_02 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1RF1LE_0LD0LE_0RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_1LF1RE_0RD0RE_0LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_03 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_0RF1LC_0RD0LC_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_0LF1RC_0LD0RC_0RA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE1LB_1LF1LF_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE1RB_1RF1RF_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1RE_1LC1RG_1RA1LF_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD1LE_1RC1LG_1LA1RF_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0LA_1RE0RA_1LA---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0RA_1LE0LA_1RA---_1RG1RF_1RB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_07 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_08 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RF0LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_09 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE0LA_1RA1LG_1RE1RF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE0RA_1LA1RG_1LE1LF_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_10 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LD0LB_0RE0LC_0RA1RF_1RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RD_1RD0RB_0LE0RC_0LA1LF_1LE0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_11 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LG_0RA1LF_1RC0LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RG_0LA1RF_1LC0RB_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_12 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RG1LD_1LE0LC_0RA1LF_0LC0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LG1RD_1RE0RC_0LA1RF_0RC0RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_13 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0RG_1LE0RF_1LF0LE_0LA1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0LG_1RE0LF_1RF0RE_0RA1RF_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RB_1RE1RA_1RF---_1LB1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1LD0LB_1LE1LA_1LF---_1RB1RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_15 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD1RC_---1LE_1LF1LB_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD1LC_---1RE_1RF1RB_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_16 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD---_1RE1RD_1LF0RE_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD---_1LE1LD_1RF0LE_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_17 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD1RC_1RF1LE_1LC0LD_1RC0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD1LC_1LF1RE_1RC0RD_1LC0LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3888_18 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0LD_1RE1LC_0RA1RB_1RG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1RD0RD_1LE1RC_0LA1LB_1LG0LB_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_19 : ~halts (TM_from_str "1RB1RC_0LC---_0LD0RD_1LE0LG_1LF0LF_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RD0LD_1RE0RG_1RF0RF_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_20 : ~halts (TM_from_str "1RB1RC_0LC---_0RA1RD_1LE0LA_1LC1LF_0LE0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LA1LD_1RE0RA_1RC1RF_0RE0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_21 : ~halts (TM_from_str "1RB1RC_0LC---_0RF0RD_1LE0RF_1RA0LG_1LG1RE_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LF0LD_1RE0LF_1LA0RG_1RG1LE_0RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1LG0LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1RG0RE_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_23 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0LD_1RE0LC_1RF0RA_1LG0RD_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG0RD_1LE0RC_1LF0LA_1RG0LD_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3888_24 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_1LF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_1RF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
