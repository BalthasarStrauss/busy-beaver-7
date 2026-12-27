(* CTL7D_4575.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4575) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_00 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RG0LD_1RE---_0RE0LF_0RC1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LG0RD_1LE---_0LE0RF_0LC1RA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_01 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LF0LD_1RE---_0RE0RB_1RC1LA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RF0RD_1LE---_0LE0LB_1LC1RA_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RB_0LC1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LB_0RC1RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_03 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LG0LD_1RE---_0RE1RF_0LG0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1RG0RD_1LE---_0LE1LF_0RG0RC_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_04 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0LE_1LE0LA_0RG1LF_0LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0RE_1RE0RA_0LG1RF_0RE0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4575_05 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD0RA_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD0LA_1LE---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_06 : ~halts (TM_from_str "1RB0LB_1RC---_0RD0RG_1LE0LE_1LD1LF_0LA1RC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD0LG_1RE0RE_1RD1RF_0RA1LC_0LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_0LD0RF_1RE1LD_1LA0LF_0RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0RD0LF_1LE1RD_1RA0RF_0LG1LA_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0LA_1LA0RG_1RF1LC_0RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_0LD0RA_1RA0LG_1LF1RC_0LF0LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LF_1LC1LE_0LD1LE_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RF_1RC1RE_0RD1RE_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_10 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_0LG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LE_0LD1LE_0LC0LF_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0RE_0RD1RE_0RC0RF_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RF_0LA1LE_1LD---_1LA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LF_0RA1RE_1RD---_1RA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_13 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RF_0LB---_0LA---_0RB1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1RD0LF_0RB---_0RA---_0LB1LG_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4575_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_0LE1LF_0LG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_0RE1RF_0RG0RF_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_15 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_1LA0RD_1LC1LF_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RB_1RA0LD_1RC1RF_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0LD_0LC1RG_1RC---_0LF1LB_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0RD_0RC1LG_1LC---_0RF1RB_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_17 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0RG0RE_1LB0RC_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0LG0LE_1RB0LC_1LE0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_18 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_1LC0LB_0LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_1RC0RB_0RG0RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1LC0RE_0RC0RA_1LG1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1RC0LE_0LC0LA_1RG1LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_20 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LA_1RE---_1LC1RG_0LA1RF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD1RA_1LE---_1RC1LG_0RA1LF_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_21 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE1RF_0RA0LF_0RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE1LF_0LA0RF_0LB---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_22 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RE1RD_1RC1RC_1LA1RD_0LD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0LE1LD_1LC1LC_1RA1LD_0RD1RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF1RD_---0RE_0LC0LE_1LA0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF1LD_---0LE_0RC0RE_1RA0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4575_24 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LC_1RE0RC_0RB1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RC_1LE0LC_0LB1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
