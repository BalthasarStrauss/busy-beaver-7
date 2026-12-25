(* CTL7D_432.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 432) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_00 : ~halts (TM_from_str "1RB0LB_1LC1LC_1LD0RA_0RE0LA_1RC1RF_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RC_1RD0LA_0LE0RA_1LC1LF_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_01 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LE1LD_1LE1LE_0LF0LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RE1RD_1RE1RE_0RF0RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_02 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1LB0RC_1LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1RB0LC_1RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_1RE0LA_0RF1RG_1LB1RE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_---0RD_1LE0RA_0LF1LG_1RB1LE_0RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LA0LC_0RB1RE_0RF0LD_0LF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RA0RC_0LB1LE_0LF0RD_0RF0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_05 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LA0LC_0RB1RE_1LD0RF_0LF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RA0RC_0LB1LE_1RD0LF_0RF0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_432_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_0RE0LG_0LF1RA_1LD0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_---0RD_0LE0RG_0RF1LA_1RD0LD_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE1LD_1LC0LG_---1RF_0RG1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LE1RD_1RC0RG_---1LF_0LG1LE_1RA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LE1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_1LB1RE_1RC0RF_---0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_1RB1LE_1LC0LF_---0RB_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_10 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RG_1LE0RB_1LA1LF_---0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LG_1RE0LB_1RA1RF_---0RA_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_11 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LG_1LF0LF_0RB---_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RG_1RF0RF_0LB---_0RF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_12 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RG_1RE0LG_1RF---_1RA0RF_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LG_1LE0RG_1LF---_1LA0LF_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_13 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_1RF0LA_0RG1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_1LF0RA_0LG1LF_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RF_1LB1LG_0RD1LB_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD1LF_1RB1RG_0LD1RB_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_15 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD0RE_1LB0RB_1LF0RD_0LA---_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD0LE_1RB0LB_1RF0LD_0RA---_0RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_16 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD---_1RF0LE_1LA1LE_0RA1RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD---_1LF0RE_1RA1RE_0LA1LG_1RF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_17 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LC_1LE0LA_1RF1LG_0LC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RC_1RE0RA_1LF1RG_0RC0LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_18 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD---_1RF1LE_1LD0LD_0RG1RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_0RD---_1LF1RE_1RD0RD_0LG1LA_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_19 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0LE_1RE0LA_1RC0RF_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0RE_1LE0RA_1LC0LF_1LD0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RC0LA_1RE0RF_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LC0RA_1LE0LF_1LD1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_21 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1LG_1RE0RA_1LF0LC_---1LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1RG_1LE0LA_1RF0RC_---1RC_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_22 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_1LE0LA_0RF---_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_1RE0RA_0LF---_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_23 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0RA_1RE---_0LF1RE_0LA1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0LA_1LE---_0RF1LE_0RA1LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_432_24 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LE_0LA1LD_---0RA_0LG0LA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RE_0RA1RD_---0LA_0RG0RA_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
