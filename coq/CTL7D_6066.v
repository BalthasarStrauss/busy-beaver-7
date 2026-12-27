(* CTL7D_6066.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6066) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_00 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0RD_1LD1LA_0RF0LG_0RD0LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---0LD_1RD1RA_0LF0RG_0LD0RA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0LD_0RE0RG_1LC1LG_---0RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0RD_0LE0LG_1RC1RG_---0LA_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6066_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_1LE1LA_0RF1LD_0RB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1RC_1RE1RA_0LF1RD_0LB---_0LB1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_03 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_0RF0LE_0LA0LC_0LB0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_0LF0RE_0RA0RC_0RB0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_04 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA0RG_0LE1RB_1LF0RD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LF_1RA0LG_0RE1LB_1RF0LD_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6066_05 : ~halts (TM_from_str "1RB0LE_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE---_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_06 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RF_1LB1LE_1RA0RB_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1LF_1RB1RE_1LA0LB_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_07 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RC_1LA1LF_---1LF_0RG0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LC_1RA1RF_---1RF_0LG0RG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RE_0RE0LF_1LA0LE_0RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LE_0LE0RF_1RA0RE_0LG---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_0RB0LE_0LA0LC_0RB---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LG_0LB0RE_0RA0RC_0LB---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_10 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RF_---1LA_1LF0LG_0RC1RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LF_---1RA_1RF0RG_0LC1LA_1RE1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_1RC1LA_0RB1LG_---0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LF_1LC1RA_0LB1RG_---0LB_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LG_0RD0LE_1RF0LC_0RA---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RG_0LD0RE_1LF0RC_0LA---_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1RA_0LD0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1LA_0RD0RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_14 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RA1LD_---1RG_0LG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LE1RD_0RB---_0RG0RA_1LA1LE_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RE1LD_0LB---_0LG0LA_1RA1RE_1LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_16 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LF1LD_0RE1LE_---0RB_0RB0LA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RF1RD_0LE1RE_---0LB_0LB0RA_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_17 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LB_1RE1RD_1LA1LD_0RB1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RB_1LE1LD_1RA1RD_0LB1RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_0LE0RG_1LG1LF_0LG1LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LB_0RE0LG_1RG1RF_0RG1RE_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_19 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD---_1RE0RG_1LA0RB_0LF1RA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD---_1LE0LG_1RA0LB_0RF1LA_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_20 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RC_0RD1LB_0LA0RF_1LG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1RD1LC_0LD1RB_0RA0LF_1RG0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RB_1LE0LE_0RC1RA_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LB_1RE0RE_0LC1LA_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_22 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0LG_1RE1LF_1LA---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD0RG_1LE1RF_1RA---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_23 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0LC_1LE1LA_1RA1LD_0RG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0RC_1RE1RA_1LA1RD_0LG0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6066_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RB_1RE0LE_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LB_1LE0RE_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
