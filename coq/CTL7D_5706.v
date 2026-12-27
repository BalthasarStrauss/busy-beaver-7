(* CTL7D_5706.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5706) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_0RE1RA_1LF1LG_0LB0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_0LE1LA_1RF1RG_0RB0LF_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_01 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1LE_1RE1LD_1RA0LC_0RB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1RE_1LE1RD_1LA0RC_0LB1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5706_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RE_0LE0RC_0RF1RG_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0LE_0RE0LC_0LF1LG_1RG0RD_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_03 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RF_0RE---_1LF1LA_1LG0RC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LF_0LE---_1RF1RA_1RG0LC_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_04 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LB1LA_1RA0RE_1RE1RF_1LC0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RB1RA_1LA0LE_1LE1LF_1RC0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_05 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1RD_0RE1LF_0RF0LA_1LA1RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1LD_0LE1RF_0LF0RA_1RA1LE_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LA_1RE1RD_1LF1RC_---0LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0RA_1LE1LD_1RF1LC_---0RA_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF0LD_0LE0LC_0RF1LD_0RB0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF0RD_0RE0RC_0LF1RD_0LB0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RF0RD_1LE0LA_0LE0RA_0RC1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_0RB1LF_1RA0LF_1RA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA1RD_0LB1RF_1LA0RF_1LA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0RD1LE_1RB0LA_1RE1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0LD1RE_1LB0RA_1LE1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_12 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD1LB_1RG0LE_0RG1LF_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD1RB_1LG0RE_0LG1RF_1RA0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_13 : ~halts (TM_from_str "1RB1LG_1RC1RG_0RD0RC_1LE1RF_0LE0RB_1RG---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_0LD0LC_1RE1LF_0RE0LB_1LG---_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_14 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LG1LD_1LE0LD_0RA0RG_1RB0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_0RG1RD_1RE0RD_0LA0LG_1LB0LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_15 : ~halts (TM_from_str "1RB1RA_0LC1LE_---1LD_1RE0LE_0RE1LF_0RA1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_---1RD_1LE0RE_0LE1RF_0LA1RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5706_16 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1RA_1LD1LE_0RF0LE_0LG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1LA_1RD1RE_0LF0RE_0RG0RF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_17 : ~halts (TM_from_str "1RB1RA_0RC1LD_1RD0RA_1LB1LE_1LG0RF_0LC1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1LD0LA_1RB1RE_1RG0LF_0RC1LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_18 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LD_1LE0RC_1LF0RB_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RD_1RE0LC_1RF0LB_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5706_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA1LF_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA1RF_---0LG_1LA1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_20 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1LB0LD_1RA---_0RA0RG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1RB0RD_1LA---_0LA0LG_0LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_21 : ~halts (TM_from_str "1RB1RA_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---0RD_0LE1RB_1RD1LF_1LE1LA_0RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA1LF_1LD0RA_1LB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA1RF_1RD0LA_1RB0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_23 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RF1LD_0RE1LE_1RA0LF_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LF1RD_0LE1RE_1LA0RF_1LC0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5706_24 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LF_0RA---_1LG0LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RF_0LA---_1RG0RC_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
