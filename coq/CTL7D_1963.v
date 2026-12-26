(* CTL7D_1963.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1963) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_00 : ~halts (TM_from_str "1RB1RG_0LC0LB_0LD1LC_1RD0RE_0LF1RF_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_0RD1RC_1LD0LE_0RF1LF_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_01 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1RE1RF_1LC0RC_0RD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1LE1LF_1RC0LC_0LD1LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_02 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RE0RD_1RC0LE_1LF1RA_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_0LE0LD_1LC0RE_1RF1LA_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_03 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LD0RD_0RE0LF_1RC1RA_1LC1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1RD0LD_0LE0RF_1LC1LA_1RC1RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_04 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RC0RD_1RE1LF_0LD---_1LG0RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1LC0LD_1LE1RF_0RD---_1RG0LA_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_05 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RD1LC_1RC0RE_1RA0LF_1LB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1LD1RC_1LC0LE_1LA0RF_1RB1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_06 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RE1LD_1LB1LF_1RD---_0LB1RA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_0LE1RD_1RB1RF_1LD---_0RB1LA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_07 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RB1LC_---1LE_1RF1LG_---0RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LB1RC_---1RE_1LF1RG_---0LG_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_08 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE0LD_0RC1LB_1RF1RD_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE0RD_0LC1RB_1LF1LD_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_09 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE0LD_1RC0RE_1LB0RF_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE0RD_1LC0LE_1RB0LF_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1963_10 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE1LD_0LC1LC_1RF0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE1RD_0RC1RC_1LF0LC_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_11 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF0RD_1LE---_1LB1LB_0RA1LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF0LD_1RE---_1RB1RB_0LA1RA_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_12 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF0RD_1LE---_1LB1LB_0RA1RF_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF0LD_1RE---_1RB1RB_0LA1LF_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_13 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1RD_1LE---_1LB1LB_0RA1RF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF1LD_1RE---_1RB1RB_0LA1LF_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_14 : ~halts (TM_from_str "1RB1RG_0LC0LF_0LF1LD_0LE1LC_1RA1LD_---0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_0RF1RD_0RE1RC_1LA1RD_---0LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_15 : ~halts (TM_from_str "1RB1RG_0LC0LF_0LF1LD_0LE1LC_1RA1RB_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_0RF1RD_0RE1RC_1LA1LB_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_16 : ~halts (TM_from_str "1RB1RG_0LC0LF_0RG0RD_1LE---_0RF1LA_0RD1LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_0LG0LD_1RE---_0LF1RA_0LD1RB_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_17 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE0LD_1RA1LC_1LD0RF_1RD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE0RD_1LA1RC_1RD0LF_1LD1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_18 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE0LD_1RA1LC_1LD0RF_1RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE0RD_1LA1RC_1RD0LF_1LD1LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_19 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LC1LC_1RB1LB_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RC1RC_1LB1RB_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_20 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1RE1LE_1LF1LD_0RA0LE_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---1LD_1LE1RE_1RF1RD_0LA0RE_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_21 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RD0RD_1LE---_0LF0LG_1LA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_0LD0LD_1RE---_0RF0RG_1RA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_22 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_0LF0LE_0LB0LD_1RF1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1RD1LC_0RF0RE_0RB0RD_1LF1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_23 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB0RD_1LE---_0LF0LG_1LA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB0LD_1RE---_0RF0RG_1RA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1963_24 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LC_0RE0LF_1LC---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RC_0LE0RF_1RC---_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
