(* CTL7D_1915.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1915) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_00 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_0LE1LD_1RA0LE_0LE0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_0RE1RD_1LA0RE_0RE0LG_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_1LE1LD_0LF1LF_0RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_1RE1RD_0RF1RF_0LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_02 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LG_0LE0RE_1LF1LC_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0RG_0RE0LE_1RF1RC_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LG_0LE1LD_1LF0LB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0RG_0RE1RD_1RF0RB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_04 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LG_0LE1LD_1LF1LC_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0RG_0RE1RD_1RF1RC_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_05 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD1LG_0LE0RE_1LF1LC_0RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD1RG_0RE0LE_1RF1RC_0LA0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_06 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD1LG_0LE1LD_1LF0LB_0RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD1RG_0RE1RD_1RF0RB_0LA0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_07 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD1RE_0LF0LC_1LF---_1RG0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD1LE_0RF0RC_1RF---_1LG0RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RF_0LE1LD_0LF0LE_1LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0LF_0RE1RD_0RF0RE_1RB1LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1915_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1LE1RC_1LA0LD_1RA0LE_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0LD---_1RE1LC_1RA0RD_1LA0RE_0LF0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1915_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LC_1RE1LC_1LC1LA_---0RE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RC_1LE1RC_1RC1RA_---0LE_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RC_0LF1LE_1LA0LA_0RB0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LC_0RF1RE_1RA0RA_0LB0RD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LC_1RA1LE_0RA0LC_0RD1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RC_1LA1RE_0LA0RC_0LD1RB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_13 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_1LE0LE_1RF0LD_0RA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_1RE0RE_1LF0RD_0LA0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_1LE0LE_1RF0LD_0RA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_1RE0RE_1LF0RD_0LA0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_15 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_1RA0LE_1RC0LF_1RD1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_1LA0RE_1LC0RF_1LD1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_16 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LB_0LE0LF_0RA0LD_1LE0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD0RB_0RE0RF_0LA0RD_1RE0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_17 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LC_1LE1RC_1LF1LD_0RA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD0RC_1RE1LC_1RF1RD_0LA0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_18 : ~halts (TM_from_str "1RB1RF_1RC1LA_0RD1RG_1LE1RE_0LF0RD_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_0LD1LG_1RE1LE_0RF0LD_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_19 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0LC_1LE1LD_1RA0LE_---1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0RC_1RE1RD_1LA0RE_---1LG_0LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_20 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0LC_1LE1LD_1RA0LE_---1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0RC_1RE1RD_1LA0RE_---1LG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_21 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RC_1LE1RD_0RA1LB_---1RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LC_1RE1LD_0LA1RB_---1LG_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_22 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LG_1LE0LD_1RA0LD_0RE1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RG_1RE0RD_1LA0RD_0LE1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1915_23 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LG_1RA0LE_1LD0LE_0RD1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RG_1LA0RE_1RD0RE_0LD1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1915_24 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0RG_1LE0RA_---0RA_1LB0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0LG_1RE0LA_---0LA_1RB0RF_0LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
