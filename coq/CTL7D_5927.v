(* CTL7D_5927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RE_1LE0LC_1RF0LC_0RG1RF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0RC_0RD0LE_1RE0RC_1LF0RC_0LG1LF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LB1LA_1LE1RF_1LB1RE_1LF0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0RB1RA_1RE1LF_1RB1LE_1RF0LG_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LA_1LB1LF_1RE1LD_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RA_1RB1RF_1LE1RD_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5927_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RD_1RA1LE_0RG0LF_0LB0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LD_1LA1RE_0LG0RF_0RB0RE_1LF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0LF_0LG1LF_1RE1LB_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LC_1RE0RF_0RG1RF_1LE1RB_0LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LB0RF_0LD0LF_1RD1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LB_1RB0LF_0RD0RF_1LD1LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_06 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LC_0LE0LA_0RF0LF_1LG0RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RC_0RE0RA_0LF0RF_1RG0LB_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RC_1LE0RF_1RF0LE_0LG0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LC_1RE0LF_1LF0RE_0RG0LA_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_0LE0LC_0RB0LF_1LD0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RG_0RE0RC_0LB0RF_1RD0RE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LB0RD_1LE0RG_1LF0RG_0LE0LA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RB0LD_1RE0LG_1RF0LG_0RE0RA_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RE_0LD1RA_0RF0RG_1LG1RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LE_0RD1LA_0LF0LG_1RG1LC_1RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RD_1LE1RB_1LF0LE_0RB0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LD_1RE1LB_1RF0RE_0LB0RG_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_12 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RB_1LC1RE_1LE1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LB_1RC1LE_1RE1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0RF0LC_0RF0RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LE_0LF0RC_0LF0LG_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5927_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RA_0LB0LC_1RF0LG_1LE1RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LA_0RB0RC_1LF0RG_1RE1LE_1LC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_15 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RE_0LD1RB_1RF0LF_0RB0LB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LE_0RD1LB_1LF0RF_0LB0RB_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_16 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LA_1LE1RE_1LB0LF_1LB0RB_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RA_1RE1LE_1RB0RF_1RB0LB_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_17 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LA_1LE1RB_0RG0LF_1LE0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RA_1RE1LB_0LG0RF_1RE0RE_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_18 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_1LE1LF_0RB1LD_1LG0LE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_1RE1RF_0LB1RD_1RG0RE_0RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LG_1RC1RA_1LG0RF_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RG_1LC1LA_1RG0LF_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_20 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1LB_0RE1RD_0LA1RF_1RE0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LD1RB_0LE1LD_0RA1LF_1LE0LG_0RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_21 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1RC_0LF1LE_0RB1LB_1RG0RF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD1LC_0RF1RE_0LB1RB_1LG0LF_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_22 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0RC_0LE0RG_0RF1LD_1LB0LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0LC_0RE0LG_0LF1RD_1RB0RA_1RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_23 : ~halts (TM_from_str "1RB---_1LC0LG_0LB1RD_0RF0RE_1LB0RD_1LE0RB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RB1LD_0LF0LE_1RB0LD_1RE0LB_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5927_24 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1RC1LA_1LG1LF_1LD0RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0LD_1LC1RA_1RG1RF_1RD0LE_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
