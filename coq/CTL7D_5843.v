(* CTL7D_5843.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5843) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_0RC1RD_1LF1LD_0LA1LB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_0LC1LD_1RF1RD_0RA1RB_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_1RG1RB_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_0RC1RE_0RF0LF_1LG1LB_0RG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_0RE1LD_1RF1RB_1RB1RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_0LE1RD_1LF1LB_1LB1LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1RE0LF_1LB0RC_1LB0LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1LE0RF_1RB0LC_1RB0RG_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1LE0LC_1LF0RB_1RC0LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1RE0RC_1RF0LB_1LC0RE_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_05 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_1RE0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RF_0LA1LE_1LE0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_06 : ~halts (TM_from_str "1RB---_1LC1LE_0RD0LB_0RF1RA_0LC0RD_1RG0RF_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD0RB_0LF1LA_0RC0LD_1LG0LF_0RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_07 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_1LF0RF_0RE0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_1RF0LF_0LE0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5843_08 : ~halts (TM_from_str "1RB---_1LC1LF_0LE0LD_0RB0LC_0RA0LF_---0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RE0RD_0LB0RC_0LA0RF_---0LG_1LB1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_09 : ~halts (TM_from_str "1RB---_1LC1RA_0LC0LD_1RE1RD_0RB0RF_1LG0RE_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RC0RD_1LE1LD_0LB0LF_1RG0LE_1RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5843_10 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF0LB_0RG0LG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF0RB_0LG0RG_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB0LF_0LE1RF_1RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_0LB0RF_0RE1LF_1LA0RG_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_12 : ~halts (TM_from_str "1RB---_1LC1RF_0RG1LD_0LE0LF_1RA0LC_1RB0RB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LG1RD_0RE0RF_1LA0RC_1LB0LB_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1RD_0RF1RC_0RA1LF_1LG0LE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE1LD_0LF1LC_0LA1RF_1RG0RE_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_0RE1RG_1RF0LF_1LG1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_0LE1LG_1LF0RF_1RG1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RB_0LE0LD_1RE0LF_0RF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LB_0RE0RD_1LE0RF_0LF0LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_16 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1RA_1LE0LF_0RD1LF_1LG0LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1LA_1RE0RF_0LD1RF_1RG0RD_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_17 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1RD0LE_0RE1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1LD0RE_0LE1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_18 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RB_1LG0RB_1LF0RC_0LF1RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LB_1RG0LB_1RF0LC_0RF1LA_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_19 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_0LD0LC_0RF0RF_1LG0RB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_0RD0RC_0LF0LF_1RG0LB_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1RD0LE_0RF1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_1LD0RE_0LF1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5843_21 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RC_1LE0LD_1RF1RE_1LG0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LC_1RE0RD_1LF1LE_1RG0LG_1LA1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_22 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LD_1LE1RE_0LB0RE_1LG1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RD_1RE1LE_0RB0LE_1RG1RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_23 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RB_0LA0LE_0LG0RF_0LC0RD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LB_0RA0RE_0RG0LF_0RC0LD_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5843_24 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LG_0RE0LB_1LF1RE_0LA1LD_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD1RG_0LE0RB_1RF1LE_0RA1RD_0LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
