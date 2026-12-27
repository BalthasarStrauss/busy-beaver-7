(* CTL7D_3530.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3530) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_00 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LC_0LE0LG_0LF0LD_1RF0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1RC_0RE0RG_0RF0RD_1LF0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_01 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LC_0LA0LE_0LF0LD_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1RC_0RA0RE_0RF0RD_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3530_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_1RE1RG_0RF0RB_1RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA1RF_1LE1LG_0LF0LB_1LA0RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1RE1RG_1RF0RD_1RB1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1LE1LG_1LF0LD_1LB1LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LE_1LA1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RE_1RA1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LF_0RG0RE_1RC1RD_---1RE_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RF_0LG0LE_1LC1LD_---1LE_0RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB1LB_0RF0LF_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB1RB_0LF0RF_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_0LD1RA_0RF1RG_1RD1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_0RD1LA_0LF1LG_1LD1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RG_0RF0LB_1RD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LG_0LF0RB_1LD1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3530_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1RF_1RE1LG_1RA---_1LD0RC_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1LF_1LE1RG_1LA---_1RD0LC_0RF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3530_10 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RD1LA_0LE0RF_1LA1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1LD1RA_0RE0LF_1RA1RE_1LG1LB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_11 : ~halts (TM_from_str "1RB0LC_1LC---_0RF0LD_0LE1LG_1RC1LE_1RF0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LF0RD_0RE1RG_1LC1RE_1LF0LG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_12 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LF1LD_1LE1LF_1RB1LA_1RG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1RF1RD_1RE1RF_1LB1RA_1LG1LE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_13 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD0LB_0RE0RC_0RF0RE_1RA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD0RB_0LE0LC_0LF0LE_1LA---_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE0LD_1RA0RF_1LF0RA_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1RE0RD_1LA0LF_1RF0LA_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_15 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LD_1LE0RF_0RF0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RD_1RE0LF_0LF0RG_1RA1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0LF_1LG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0RF_1RG0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_17 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD1LA_0RE1RA_0RF0LB_0RG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD1RA_0LE1LA_0LF0RB_0LG1RD_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE1LA_1RC1RA_1RF0RF_0LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LE1RA_1LC1LA_1LF0LF_0RA0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_19 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RE0RD_0LG0RB_0RF1LA_1LB1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LE0LD_0RG0LB_0LF1RA_1RB1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_20 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG1RD_---0RE_1LF0RA_0LB0LA_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG1LD_---0LE_1RF0LA_0RB0RA_1LG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RF0LD_1LE1LA_1RC1LG_0RA1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LF0RD_1RE1RA_1LC1RG_0LA1LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_22 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA1LC_0RG0RF_1LE1RE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA1RC_0LG0LF_1RE1LE_0RD0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_23 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RF_0RE1RA_0LF1LC_1RG0LE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LF_0LE1LA_0RF1RC_1LG0RE_1RE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3530_24 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD0RF_1LE1RG_1LB0LB_1RC---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD0LF_1RE1LG_1RB0RB_1LC---_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
