(* CTL7D_5957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_0LF0LE_1RB0RA_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_0RF0RE_1LB0LA_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1LC_0RA1LD_0LB---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0LD1RC_0LA1RD_0RB---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1LD_0RA1LD_0LB---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0LD1RD_0LA1RD_0RB---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF0LB_0LG0LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF0RB_0RG0RD_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_1LB0LC_1LD1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_1RB0RC_1RD1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5957_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RA_0LA0RA_0LB0LF_0RG0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LA_0RA0LA_0RB0RF_0LG0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_06 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD---_0LD1RA_1LF0RB_1RG0RF_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD---_0RD1LA_1RF0LB_1LG0LF_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1LG_0RE0LF_1RF0RB_1LD1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1RG_0LE0RF_1LF0LB_1RD1LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LD_0LF0LG_0RF0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RD_0RF0RG_0LF0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LE_0LF0LG_0LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA0RE_0RF0RG_0RC1LC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LE_1LC1RF_1LD0LA_0LF0RG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RE_1RC1LF_1RD0RA_0RF0LG_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_11 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RG_0LB1LA_0RF0LD_---0RB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LG_0RB1RA_0LF0RD_---0LB_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_12 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD0RA_0LE---_0LF0RF_0RG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0LD0LA_0RE---_0RF0LF_0LG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_14 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RC_1LF0RA_0LA---_1LG0LB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LC_1RF0LA_0RA---_1RG0RB_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_15 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0LB_1RE---_1LA1RG_0RE0LC_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD0RB_1LE---_1RA1LG_0LE0RC_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_16 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD1LA_1LE---_0LE1RA_1LF0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD1RA_1RE---_0RE1LA_1RF0LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5957_17 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RC_0LE0LA_0LG0RF_0RD1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LC_0RE0RA_0RG0LF_0LD1RD_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_18 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD1RA_1RE1LD_1LA1RC_0LG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD1LA_1LE1RD_1RA1LC_0RG0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_19 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1LD_1RD0RE_0RF1RE_1LC0LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RA1RD_1LD0LE_0LF1LE_1RC0RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_20 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RF0RD_0LB1LE_0LD1RC_1RE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LF0LD_0RB1RE_0RD1LC_1LE0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA0RF_1LB0LA_0RC0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_23 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_0LE0RD_0RA1LF_0LC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_0RE0LD_0LA1RF_0RC0RG_---0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5957_24 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LE0RB_0RC1RD_1LA---_0LG0LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RE0LB_0LC1LD_1RA---_0RG0RA_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
