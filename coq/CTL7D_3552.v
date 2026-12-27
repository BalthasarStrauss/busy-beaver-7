(* CTL7D_3552.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3552) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_00 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RF0LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LF0RF_1RG0RA_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LA---_0RG0LF_1LE1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_0RA---_0LG0RF_1RE1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_03 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_1RB1RA_0LD0LF_0LE1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_1LB1LA_0RD0RF_0RE1RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RA_1LE0LD_0LF1LC_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LA_1RE0RD_0RF1RC_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_05 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RF_1LF1LE_1LC0LE_0LG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LF_1RF1RE_1RC0RE_0RG1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_06 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LF_1LE1RG_1LA0LE_0LC1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RF_1RE1LG_1RA0RE_0RC1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD---_1LA1LD_1LA0LE_0RG1RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD---_1RA1RD_1RA0RE_0LG1LG_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_08 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_09 : ~halts (TM_from_str "1RB1LF_0LC0LC_1RD1RC_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RC_1LD1LC_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RA1LA_1RE1RG_1LA0LC_0LC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LA1RA_1LE1LG_1RA0RC_0RC1RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_11 : ~halts (TM_from_str "1RB1LF_0LC1RB_0RD1RC_1LE1RC_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0LD1LC_1RE1LC_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_12 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LC1RE_1LF0LA_0LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RC1LE_1RF0RA_0RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RF_0LE1RG_1LC1LE_0LF0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LF_0RE1LG_1RC1RE_0RF0RC_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RA_1LB---_1LA1LG_1RG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1LA_1RB---_1RA1RG_1LG0RA_1LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_15 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RA_1LE0RG_1LB0LF_0LE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LA_1RE0LG_1RB0RF_0RE0LC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_16 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD---_1LE0LE_1RB0LD_1RB1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD---_1RE0RE_1LB0RD_1LB1LG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_17 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1RB_1LD1LE_0LA0LD_0RD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1LB_1RD1RE_0RA0RD_0LD0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_18 : ~halts (TM_from_str "1RB1LF_0RC1LF_1LD0LB_1RE1LD_1LA0RD_1LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1RD0RB_1LE1RD_1RA0LD_1RG0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_19 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RD_0RE1RB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LD_0LE1LB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3552_20 : ~halts (TM_from_str "1RB1LF_0RC1RF_1RD1RG_1RE1LC_1LA0RB_1RD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1LD1LG_1LE1RC_1RA0LB_1LD0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_21 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD---_1RE0RF_1LA1LA_1LA0LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD---_1LE0LF_1RA1RA_1RA0RE_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_22 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RE0RD_0RB1RB_1RF1RG_0LA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LE0LD_0LB1LB_1LF1LG_0RA1RE_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_23 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RD0LC_1LA1RD_---1RC_1LE1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0LD0RC_1RA1LD_---1LC_1RE1RG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3552_24 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_---1LD_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_---1RD_0RF1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
