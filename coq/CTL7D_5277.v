(* CTL7D_5277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_00 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1LC_1RE0LF_1LB0RD_1LA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1RC_1LE0RF_1RB0LD_1RA---_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_01 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RE_1LB0RG_1RB1RF_1RD---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LE_1RB0LG_1LB1LF_1LD---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1LB1LD_0LA0RG_0RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LF_1RB1RD_0RA0LG_0LA1LE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_03 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LA1LE_1LF1LE_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RA1RE_1RF1RE_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_04 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD0RB_0RE0LA_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD0LB_0LE0RA_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1RC_1LE1RF_0LC1LA_1LF0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1LC_1RE1LF_0RC1RA_1RF0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RF0RE_1RD0RA_0LB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_1LF0LE_1LD0LA_0RB1LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_07 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0RA_0RE0LB_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0LA_0LE0RB_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_08 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LF_0RE---_1LF1RG_0LC1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RF_0LE---_1RF1LG_0RC1LD_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_09 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD0RA_0LE0RE_1RF---_1LG0LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD0LA_0RE0LE_1LF---_1RG0RG_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_10 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RF_1LE0RG_0LA0LD_0LD1RC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LF_1RE0LG_0RA0RD_0RD1LC_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LF_1RE1RA_1LF0LD_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0RF_1LE1LA_1RF0RD_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_0RE0LA_0RF1RA_0LG1RF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RC_0LE0RA_0LF1LA_0RG1LF_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD---_1RE0LG_0RA1LF_0RA0LF_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD---_1LE0RG_0LA1RF_0LA0RF_0RE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_15 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_0LE0LD_1RF1RB_1LF0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_0RE0RD_1LF1LB_1RF0LE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_16 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1RA---_0LG1RF_0RE0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RE_1LA---_0RG1LF_0LE0LD_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_17 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RE0LD_1LB0LD_1RB1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0LE0RD_1RB0RD_1LB1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_18 : ~halts (TM_from_str "1RB0LC_1LC0RE_---1LD_1LE0LG_0RF1RF_1LG1RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_---1RD_1RE0RG_0LF1LF_1RG1LB_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_19 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_1RE0RB_0RG1LF_0LA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_1LE0LB_0LG1RF_0RA1RC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_20 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RB_1LA0LD_1RF0RE_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LB_1RA0RD_1LF0LE_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_21 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1LE_1RF1LC_0LC1RD_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1RE_1LF1RC_0RC1LD_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5277_22 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD---_1RE1LA_1LD1RF_1RB0RG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD---_1LE1RA_1RD1LF_1LB0LG_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_23 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE1RG_1LA1LF_0RA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE1LG_1RA1RF_0LA1RE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5277_24 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RE_1RC0LA_0RF1LD_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LE_1LC0RA_0LF1RD_1LD1LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
