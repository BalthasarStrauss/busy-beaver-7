(* CTL7D_579.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 579) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD1RE_1LA0LC_1LD0RA_1LD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD1LE_1RA0RC_1RD0LA_1RD0LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD1RE_1LA0LC_1LD0RA_1LD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD1LE_1RA0RC_1RD0LA_1RD1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_04 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_579_05 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_1RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_1LD1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_06 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RG_0LE1LE_1RA1LC_---0RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD0LG_0RE1RE_1LA1RC_---0LD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_07 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RG_0LE1LE_1RA1LC_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD0LG_0RE1RE_1LA1RC_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_08 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1LE_1LA0LC_1LC0RA_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1RE_1RA0RC_1RC0LA_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_09 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD0LE_1LE1RB_0LC1LA_1LC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1LD0RE_1RE1LB_0RC1RA_1RC1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_10 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD1RA_1RE0RE_1LB---_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1LD1LA_1LE0LE_1RB---_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_11 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LC0LD_1RF0LE_0LB1LD_0RE1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RC0RD_1LF0RE_0RB1RD_0LE1LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_12 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_0LE0RA_1RD1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_0RE0LA_1LD1RF_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_579_13 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD1RA_1RF0LE_1LD0LE_1RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD1LA_1LF0RE_1RD0RE_1LA0LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_14 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LA1LD_0RD1RE_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RA1RD_0LD1LE_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_15 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD0RB_---1LE_1RD1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD0LB_---1RE_1LD1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_16 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD0RB_1LE1LD_0LF0RG_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD0LB_1RE1RD_0RF0LG_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_17 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RC_0LF0LE_1RA1LE_---0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD1LC_0RF0RE_1LA1RE_---0RG_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_18 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD0LC_1LE1RF_1RG0LB_0RE0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1LD0RC_1RE1LF_1LG0RB_0LE0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_579_19 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LB1RD_0RG0LE_1LC1LF_0LA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RC_1RB1LD_0LG0RE_1RC1RF_0RA1RD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_20 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RA_1RF1LE_1LB0LD_1LG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LA_1LF1RE_1RB0RD_1RG---_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_21 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD1RE_1LB0LC_0RB1RF_0RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RD1LE_1RB0RC_0LB1LF_0LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_22 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD1RE_1LB0LC_1LB1RF_0RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RD1LE_1RB0RC_1RB1LF_0LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_23 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD0RF_1RA1LE_---0LF_1LG1LB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1RD0LF_1LA1RE_---0RF_1RG1RB_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_579_24 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0RB_1LB1RA_0LD0LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1LD0LB_1RB1LA_0RD0RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
