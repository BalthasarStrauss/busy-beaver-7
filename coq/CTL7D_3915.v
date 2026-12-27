(* CTL7D_3915.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3915) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_00 : ~halts (TM_from_str "1RB0RD_0RC0RF_0LD1RA_1LE1LB_1RC0LE_1RG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0RD1LA_1RE1RB_1LC0RE_1LG0RD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_01 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LE_0LE0RE_1RF0LC_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RE_0RE0LE_1LF0RC_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_02 : ~halts (TM_from_str "1RB0RD_0RC1RC_0RD0RG_1LE1RA_1LF1LD_0LB0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LC_0LD0LG_1RE1LA_1RF1RD_0RB0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3915_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE0RF_1RA0RE_1LG0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RB_1LE0LF_1LA0LE_1RG0LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LD_1RE1LF_1RC0RG_0LF0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RD_1LE1RF_1LC0LG_0RF0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1LD_1LE1LF_0RE0LF_1LA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_---1RD_1RE1RF_0LE0RF_1RA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE0LD_1LA0LB_0RF0LB_1RG---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RE0RD_1RA0RB_0LF0RB_1LG---_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LD_0RE1RB_---1LB_0LG0LC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RD_0LE1LB_---1RB_0RG0RC_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_08 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LC1RA_1LD0LE_1LA1LF_---0LG_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RC1LA_1RD0RE_1RA1RF_---0RG_0LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_09 : ~halts (TM_from_str "1RB0RD_1LC0RC_---0RD_0LE1LD_1RF0LF_1RG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_---0LD_0RE1RD_1LF0RF_1LG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_10 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RB1LD_1RE0LG_1RF1RA_1LB---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LB1RD_1LE0RG_1LF1LA_1RB---_1RD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD0LB_1RA1LA_1LB1RF_0RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD0RB_1LA1RA_1RB1LF_0LG0LD_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LA_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RA_0RF1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1RA0LE_0LC1LC_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1LA0RE_0RC1RC_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1LB_0LE0LC_1LA1LG_1RB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD1RB_0RE0RC_1RA1RG_1LB1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_15 : ~halts (TM_from_str "1RB0RD_1LC1LB_0RA0LC_---1LE_1RE0RF_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_0LA0RC_---1RE_1LE0LF_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_16 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA1LC_1LE1RD_1LF0LC_1LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA1RC_1RE1LD_1RF0RC_1RC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_17 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA0RF_1LB0RG_1RC0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA0LF_1RB0LG_1LC0RE_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_18 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LB_1RG1RE_1LB1RA_1LB1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD0RB_1LG1LE_1RB1LA_1RB1RB_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_19 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LG0LD_1LE1LF_0LF1LB_0RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RG0RD_1RE1RF_0RF1RB_0LA0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_20 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_0LD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_0RD1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_21 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LD_1RE0LF_1RC1RE_1LB0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA1RD_1LE0RF_1LC1LE_1RB0LF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_22 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0RB_0LE0LC_1RF0LG_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD0LB_0RE0RC_1LF0RG_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3915_23 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD1RG_1RA1LE_0LC0LD_0LB1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD1LG_1LA1RE_0RC0RD_0RB1LF_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3915_24 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LE_1LF0LC_0LB1LE_0LG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0RE_1RF0RC_0RB1RE_0RG1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
