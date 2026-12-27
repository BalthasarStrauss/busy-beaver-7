(* CTL7D_4998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4998_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RE0LF_1RA---_1LG0RC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1LE0RF_1LA---_1RG0LC_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_01 : ~halts (TM_from_str "1RB1RE_1LC0LG_---0LD_1LE1LE_1LF0LB_1RA1LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_---0RD_1RE1RE_1RF0RB_1LA1RE_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LA1LD_0LE1LC_1RA1LF_0LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RA1RD_0RE1RC_1LA1RF_0RG0RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD0LC_1RD0RB_---1RF_1RA0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD0RC_1LD0LB_---1LF_1LA0RG_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD0LC_1RD0RB_1RG0LF_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD0RC_1LD0LB_1LG0RF_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0LB0LC_1RF0LD_0RB---_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_0RB0RC_1LF0RD_0LB---_0RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0LB0LC_1RF0LD_0RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_0RB0RC_1LF0RD_0LB---_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_---0LD_0RE0LF_1LF0RA_1LG1RB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---0RD_0LE0RF_1RF0LA_1RG1LB_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RE1LD_1LC0LC_0RG1RF_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1LE1RD_1RC0RC_0LG1LF_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4998_09 : ~halts (TM_from_str "1RB1RE_1LC1LG_0LE0LD_1LB---_1RF0RE_0RA0RC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0RE0RD_1RB---_1LF0LE_0LA0LC_0LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_10 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RD1LB_---1RE_0RD1RF_1RA0LC_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LD1RB_---1LE_0LD1LF_1LA0RC_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF1LD_1RE0LF_1RG0RD_0LD1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF1RD_1LE0RF_1LG0LD_0RD1LB_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0LE0RB_0RA1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_0RE0LB_0LA1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_1LE0LC_1RA0RF_0RF0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_1RE0RC_1LA0LF_0LF0LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_14 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_0LE1LB_1RF0RC_1RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_0RE1RB_1LF0LC_1LG1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_15 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE1LD_1LC0LC_0RG1RF_---1LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE1RD_1RC0RC_0LG1LF_---1RG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_16 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE1LD_1LC0LC_0RG1RF_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE1RD_1RC0RC_0LG1LF_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_17 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_1RG0LE_1LF1RF_0LD0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LA_1LG0RE_1RF1LF_0RD0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_18 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE1RG_0LB---_1RB0LB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD0LB_1RE1LG_0RB---_1LB0RB_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_19 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RG_1LE0RB_1LA0LE_1LB1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1LG_1RE0LB_1RA0RE_1RB1LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_20 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD1LC_1RE0RA_1RF0RF_0LB1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1LD1RC_1LE0LA_1LF0LF_0RB1RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_21 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1LE_1RD1LE_1LC0LB_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1RE_1LD1RE_1RC0RB_1LA0LG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_22 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RB_0LE0LD_1LF0RG_1RA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1LB_0RE0RD_1RF0LG_1LA0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_23 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD1LA_1LB1LE_1LF0RA_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RD1RA_1RB1RE_1RF0LA_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4998_24 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RB_---1LA_0RC0RD_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LB_---1RA_0LC0LD_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
