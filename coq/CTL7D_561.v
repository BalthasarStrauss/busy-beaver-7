(* CTL7D_561.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 561) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_00 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD1RB_0LE---_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD1LB_0RE---_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_01 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1RB_1LE0RG_0LA1LD_1LD0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1LB_1RE0LG_0RA1RD_1RD0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_02 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE0LD_1RE1LC_1RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE0RD_1LE1RC_1LG0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_561_03 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RB_1LE0RC_1RB0LD_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LB_1RE0LC_1LB0RD_1LG1RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_04 : ~halts (TM_from_str "1RB0RC_0RC0RF_1RD0LG_0RE1LG_1LA---_1LG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1LD0RG_0LE1RG_1RA---_1RG0LA_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_05 : ~halts (TM_from_str "1RB0RC_0RC0RF_1RD1LA_0LE0RG_1RF1LD_1RA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1LD1RA_0RE0LG_1LF1RD_1LA---_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_06 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD0RD_0LE0LE_1RF0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LG_1RD0LD_0RE0RE_1LF0RF_1LA0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_07 : ~halts (TM_from_str "1RB0RC_0RC1LB_0RD1RD_1RE0LG_1RF1RA_1LD1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RB_0LD1LD_1LE0RG_1LF1LA_1RD1RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_08 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LA0LF_1RE0RD_1LC1RB_1LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_1RA0RF_1LE0LD_1RC1LB_1RC1RG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_09 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LD0RF_0LE0LG_0RF1LE_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_1RD0LF_0RE0RG_0LF1RE_1LA0RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_10 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD0RG_1RE---_1LF1RC_1LG0LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_0RD0LG_1LE---_1RF1LC_1RG0RB_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_11 : ~halts (TM_from_str "1RB0RC_0RC1LE_1LD0RG_0LB---_1LF1RC_1LG0LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1RD0LG_0RB---_1RF1LC_1RG0RB_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_12 : ~halts (TM_from_str "1RB0RC_0RC1LE_1LD1RC_1LE1RA_1LB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1RD1LC_1RE1LA_1RB1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_13 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD0LD_1RE1LG_1LF0LA_0LC0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD0RD_1LE1RG_1RF0RA_0RC0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_14 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RA_1LE0LE_0LF1LD_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LA_1RE0RE_0RF1RD_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_15 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_0RE0LG_1LF0LB_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_0LE0RG_1RF0RB_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_16 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_0RE0LG_1LF1RD_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_0LE0RG_1RF1LD_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_17 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1RA1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_18 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_1RE1LG_1LB0LA_0LC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_1LE1RG_1RB0RA_0RC0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_19 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_1RE1LG_1LB0LA_0LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_1LE1RG_1RB0RA_0RC1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_20 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LD_1RE1LG_1LF0LA_1RB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD0RD_1LE1RG_1RF0RA_1LB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_21 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD0RD_0LE0RG_1RF0LF_1RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD0LD_0RE0LG_1LF0RF_1LA1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_22 : ~halts (TM_from_str "1RB0RC_0RC1RC_1RD1LC_1RE1LF_1LB0LA_---0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1LD1RC_1LE1RF_1RB0RA_---0RG_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_23 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LD1RG_1LE0RA_1RB0LF_1LD0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LD_1RD1LG_1RE0LA_1LB0RF_1RD0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_561_24 : ~halts (TM_from_str "1RB0RC_0RC1RE_1LD1RB_1LE---_0RF0LC_1LG1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LE_1RD1LB_1RE---_0LF0RC_1RG1RF_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
