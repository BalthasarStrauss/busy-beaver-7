(* CTL7D_3656.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3656) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD0RG_---1LE_0LA0RF_1LF0LB_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RD0LG_---1RE_0RA0LF_1RF0RB_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA1RE_1LG1LB_1RA0RF_1LF0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA1LE_1RG1RB_1LA0LF_1RF0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_02 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD---_0LE1RE_1RF1RG_1LB1RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD---_0RE1LE_1LF1LG_1RB1LD_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1LG_1RG1LE_---0RF_0LA1LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RB1RG_1LG1RE_---0LF_0RA1RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3656_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD1RE_1LE0RB_0RF0LC_---1RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD1LE_1RE0LB_0LF0RC_---1LG_1LB1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RD_1LA1LE_1RD0RA_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA1LD_1RA1RE_1LD0LA_0LE1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_1LA0LE_0LD1LD_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LC_1RA0RE_0RD1RD_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RB_1LA1LE_1RG1LD_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LB_1RA1RE_1LG1RD_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RF_1RE1RB_1LA1LE_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD1LF_1LE1LB_1RA1RE_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_09 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RD1LC_1LB0RC_1LF1RE_---0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LD1RC_1RB0LC_1RF1LE_---0RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_10 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LA1RD_0RB---_1RF0LA_1RG0RE_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1RA1LD_0LB---_1LF0RA_1LG0LE_0LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1LD_1RF0LG_1LD1RA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA1RD_1LF0RG_1RD1LA_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_12 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RG_0LE1RC_1LF1LD_0LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_0LD1LG_0RE1LC_1RF1RD_0RB1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3656_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RG_1LE0RG_1LA1LF_1LD---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1LG_1RE0LG_1RA1RF_1RD---_0LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_15 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LC_1LA1RF_1LC0LG_1RA---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RC_1RA1LF_1RC0RG_1LA---_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD---_1LD1RE_0LF0LA_1LA1RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD---_1RD1LE_0RF0RA_1RA1LG_0LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_17 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RA_1LA1LA_1LF---_0LA0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LA_1RA1RA_1RF---_0RA0RG_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_18 : ~halts (TM_from_str "1RB0LE_0RC1LD_0RD0LC_1RE1LB_0RF1LG_1LA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0LD0RC_1LE1RB_0LF1RG_1RA1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_19 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA---_0RD1LG_1LE1RE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA---_0LD1RG_1RE1LE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_20 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1LF_1RF0LG_1LD0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0RA1RF_1LF0RG_1RD0LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_21 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RG_0LA---_1LF1RB_0LG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LG_0RA---_1RF1LB_0RG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_22 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_1LA1LG_0LF0LD_1LC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LC_1RA1RG_0RF0RD_1RC1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_23 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1LE_1LE0RB_1LF1LD_1LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD1RE_1RE0LB_1RF1RD_1RC0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3656_24 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LE0LD_1RA---_0RF0LB_1RG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RE0RD_1LA---_0LF0RB_1LG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
