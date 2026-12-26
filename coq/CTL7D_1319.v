(* CTL7D_1319.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1319) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF0RG_1RA0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF0LG_1LA0RG_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0LF1LE_1RA0LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_1RE0RD_0RF1RE_1LA0RF_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1319_02 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RF_1LF1LE_0LD1LD_1LA0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LF_1RF1RE_0RD1RD_1RA0RD_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LE0LC_1RF0LD_0LG0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RE0RC_1LF0RD_0RG0LE_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_1LE0LD_0LF0LD_1RA1RF_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_1RE0RD_0RF0RD_1LA1LF_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_1LE1RD_1LG1LF_1LA1LE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_1RE1LD_1RG1RF_1RA1RE_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_06 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LB_0LD1RE_1RF0RA_1LF0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RB_0RD1LE_1LF0LA_1RF0RG_1RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RB_0RE0LG_1LF0RF_0LG0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LB_0LE0RG_1RF0LF_0RG0LB_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LB0LE_0RG0LD_1RG0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RB0RE_0LG0RD_1LG0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LE0LE_1RB0LF_1RA0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1RE0RE_1LB0RF_1LA0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_10 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0LE_1RE0LB_1LF0RA_1RE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD0RE_1LE0RB_1RF0LA_1LE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_11 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RE0LC_0RF1RG_1RA1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1RC_1LE0RC_0LF1LG_1LA1RG_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_12 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_1LB0LD_1RG1RF_1LD1RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_1RB0RD_1LG1LF_1RD1LB_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1LD0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1RD0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_14 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0LE_0LB0RD_1RF1LG_0LE0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0RE_0RB0LD_1LF1RG_0RE0LA_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LA0LE_1LB0LF_1LG0LC_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RA0RE_1RB0RF_1RG0RC_0RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_16 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LG_1LF0RE_1RD1LA_1LE0LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1RG_1RF0LE_1LD1RA_1RE0RC_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_17 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1LC_0LE0LG_0RA1RE_---0RE_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1RC_0RE0RG_0LA1LE_---0LE_0RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_18 : ~halts (TM_from_str "1RB0LA_0RC0LA_1RD0RE_1LE1RB_1RA0RF_1LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_1LD0LE_1RE1LB_1LA0LF_1RG1LF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_19 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_20 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RA_1LE1RG_1LF1LD_1LA0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0LA_1RE1LG_1RF1RD_1RA0LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_21 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LB0LE_1LG0RF_---0RA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RB0RE_1RG0LF_---0LA_0LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RB_0LE1LA_---1LF_1RD1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LB_0RE1RA_---1RF_1LD1RG_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_23 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA1RD_1LA---_1LD0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA1LD_1RA---_1RD0LG_0LF1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1319_24 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD0LE_1RE0RG_1LF0LE_---1LC_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD0RE_1LE0LG_1RF0RE_---1RC_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
