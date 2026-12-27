(* CTL7D_3333.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_00 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1LF_0LB0LE_1RF1LD_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1RF_0RB0RE_1LF1RD_1LG0LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3333_01 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD0LC_1RE0RG_1RF0RA_1LB1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RC_1LD0RC_1LE0LG_1LF0LA_1RB1LE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_02 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_03 : ~halts (TM_from_str "1RB1RB_0RC0LA_1RD0LD_1RE1LG_1LF0LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RA_1LD0RD_1LE1RG_1RF0RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RA1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_05 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LA---_1LE0RA_1RD0LF_1LG0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LD_1RA---_1RE0LA_1LD0RF_1RG0RE_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_06 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LF0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RF0LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_07 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RG0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_08 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LG0LD_1LE0LB_1RF1LE_1LB0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1RC_0RG0RD_1RE0RB_1LF1RE_1RB0LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_09 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_0LC1LF_0RD1RA_1LG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LA1RD_0RC1RF_0LD1LA_1RG---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3333_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE0LD_1RC1LF_---1RA_1RF0LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LE0RD_1LC1RF_---1LA_1LF0RA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_11 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0RG_1LE1RA_1LF0LE_1LG0LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0LG_1RE1LA_1RF0RE_1RG0RF_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_12 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_1LE0LD_1RB0LG_0RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LA_1RE0RD_1LB0RG_0LG---_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_13 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0RB1LE_1LF0RF_0RA1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0LB1RE_1RF0LF_0LA1RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_14 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0LG_1LE0LC_0RF1RE_1LB1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1RD0RG_1RE0RC_0LF1LE_1RB1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_15 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD1LG_1LE0LC_0RF1RE_1LB1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1RD1RG_1RE0RC_0LF1LE_1RB1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_16 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD---_1LE1LF_0LF0RF_1RG0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0LD---_1RE1RF_0RF0LF_1LG0RD_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3333_17 : ~halts (TM_from_str "1RB1RC_0LC---_0RD1RC_1RE1RF_1LF0RE_1RA1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LD1LC_1LE1LF_1RF0LE_1LA1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_18 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RA0RD_1LB0RG_1RF1LB_0RA---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RE_1LA0LD_1RB0LG_1LF1RB_0LA---_1LE1LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_19 : ~halts (TM_from_str "1RB1RC_0LC0RF_0LD1LD_1LE1LB_1RA1LA_---1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_0RD1RD_1RE1RB_1LA1RA_---1LG_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_20 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RE0LD_1LB0RG_0RA1RD_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1LE0RD_1RB0LG_0LA1LD_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_21 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE0RE_0LF1LD_1LG1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE0LE_0RF1RD_1RG1RE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_22 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1RD0LA_1LF1RA_1LG0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1LD0RA_1RF1LA_1RG0RF_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_23 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD1LF_0LE0LD_1RE1LB_1LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD1RF_0RE0RD_1LE1RB_1RD0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3333_24 : ~halts (TM_from_str "1RB1RC_1LA---_1RE0LD_0RA0RC_0LF0RF_1RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LE0RD_0LA0LC_0RF0LF_1LD0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
