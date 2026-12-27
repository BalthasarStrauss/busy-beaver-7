(* CTL7D_3527.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3527) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LD0LE_1RD1LF_0LA0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LG_0RD0RE_1LD1RF_0RA0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_01 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RF_1RE0LE_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LF_1LE0RE_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LG_1LE1RC_1LF0LF_0RG0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RG_1RE1LC_1RF0RF_0LG0RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG0RA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG0LA_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LD_0LE1LC_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RD_0RE1RC_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LE0LC_0RF0LD_1RB1LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RE0RC_0LF0RD_1LB1RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RG_1RE1RA_1LF0LB_1LB0LF_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LG_1LE1LA_1RF0RB_1RB0RF_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_07 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1LE0RF_1LA1LE_0RD1LC_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RG_1RE0LF_1RA1RE_0LD1RC_1RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_0RB1LE_0LG0RF_1RA0LE_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LE_0LB1RE_0RG0LF_1LA0RE_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_09 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RB_1LE0RG_1LF0LF_1RC0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0LB_1RE0LG_1RF0RF_1LC0RE_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_10 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_1LA0LC_0RB1RF_0RC1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_1RA0RC_0LB1LF_0LC1LG_0RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_11 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RC_0RE1RG_1LF0LG_1RD0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LC_0LE1LG_1RF0RG_1LD0RE_1RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RB0LC_0LC0RA_1RG0RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LB0RC_0RC0LA_1LG0LF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_13 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RG_1LE0RE_0LF1LE_1RA0LF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LG_1RE0LE_0RF1RE_1LA0RF_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_14 : ~halts (TM_from_str "1RB0LA_0LC---_1LA0LD_1RE0LG_0RF0RG_0RG1LB_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RA0RD_1LE0RG_0LF0LG_0LG1RB_1RE1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_15 : ~halts (TM_from_str "1RB0LA_0LC0RA_1LE1RD_0RC1RG_1LF0LF_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LA_1RE1LD_0LC1LG_1RF0RF_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3527_16 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LC1LA_0RB0LG_0RA1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RC1RA_0LB0RG_0LA1RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_17 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RE1LD_1LC1LA_1RA0RF_---1RC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_1LE1RD_1RC1RA_1LA0LF_---1LC_0LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3527_18 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RF1LA_0RE0LC_0RB1RG_1LA---_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1LF1RA_0LE0RC_0LB1LG_1RA---_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_19 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1LC_0LE0LG_0RA1RE_---0RE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1RC_0RE0RG_0LA1LE_---0LE_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_20 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0RD_0LE1LF_0RA1LD_0LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0LD_0RE1RF_0LA1RD_0RA0RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_21 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LC_1LE0LG_1RB0LF_1LE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RC_1RE0RG_1LB0RF_1RE0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_22 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LF_1LE0LE_1RB0LD_1LF0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RF_1RE0RE_1LB0RD_1RF0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_23 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RG_0LE---_0LD0LF_1RA0LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LG_0RE---_0RD0RF_1LA0RA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3527_24 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_1LA0RG_0LA0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_1RA0LG_0RA0RF_1RE0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
