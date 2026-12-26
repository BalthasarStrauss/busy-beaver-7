(* CTL7D_1595.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1595) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_00 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_0LB---_1RA1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_0RB---_1LA1RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_01 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_0RF---_1RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_0LF---_1LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_02 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_1LD---_1RA1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_1RD---_1LA1RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_03 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RG_1LA0LB_0RF0LE_1LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LG_1RA0RB_0LF0RE_1RC---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_04 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RG_1LA0LB_1RF0LE_0LB---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LG_1RA0RB_1LF0RE_0RB---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_05 : ~halts (TM_from_str "1RB1RE_0RC1RD_0RD1LC_1LA1RA_0RE0LF_1LC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_0LD1RC_1RA1LA_0LE0RF_1RC1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_06 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA---_1LE0RA_0LG1LF_1LG0LB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA---_1RE0LA_0RG1RF_1RG0RB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD0RF_0RA1RE_1LF1RD_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD0LF_0LA1LE_1RF1LD_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_08 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LG_1RA0RE_0LF0LG_---1LC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RG_1LA0LE_0RF0RG_---1RC_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_09 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LG_1RA0RE_0LF0LG_---1RC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RG_1LA0LE_0RF0RG_---1LC_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LG_1RA0RE_1LF0LG_---0RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RG_1LA0LE_1RF0RG_---0LE_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_11 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LG_1RA0RF_1LD0LG_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RG_1LA0LF_1RD0RG_---0RG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_12 : ~halts (TM_from_str "1RB1RE_0RC1RD_1RD0LF_1RE1RG_1LF0RA_1RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1LD0RF_1LE1LG_1RF0LA_1LE0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_13 : ~halts (TM_from_str "1RB1RE_0RC1RE_0RD---_1LE0RF_0LF0LE_1LG1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LE_0LD---_1RE0LF_0RF0RE_1RG1LA_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_14 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1595_15 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_16 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_17 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD0LC_0RA1LF_0RF1RA_1LC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD0RC_0LA1RF_0LF1LA_1RC0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_18 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0LE_1LA1LD_1LD1LC_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0RE_1RA1RD_1RD1RC_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_19 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0RD_1LE0RG_0LF0LE_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0LD_1RE0LG_0RF0RE_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_20 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1LA_1LE1RD_---0LC_0RB1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1RA_1RE1LD_---0RC_0LB1LG_1LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_21 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1LA_1LE1RD_---0LC_0RB1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1RA_1RE1LD_---0RC_0LB1LG_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_22 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1LA_1LE1RD_---0LC_0RB1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1RA_1RE1LD_---0RC_0LB1LG_1LA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1595_23 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1LA_1LE1RG_0RF0LC_0RC0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1RA_1RE1LG_0LF0RC_0LC0LB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1595_24 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1RB_1LE1LA_1RC0LD_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1LB_1RE1RA_1LC0RD_1LA1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
