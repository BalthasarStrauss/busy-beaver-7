(* CTL7D_3271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3271_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0LC_1RE0LC_1RB0RA_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0RC_1LE0RC_1LB0LA_0LE1LG_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC0RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC0LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_02 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD1LB_1RE0LG_0RA0LF_0RB1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD1RB_1LE0RG_0LA0RF_0LB1LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_03 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LD0LB_1RE0LC_1RA0RD_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RD0RB_1LE0RC_1LA0LD_0LB0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_1LB1RA_0LA1LA_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LD0RB_1RB1LA_0RA1RA_0LG1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1LD_1LC0LC_1RB1RF_0RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1RD_1RC0RC_1LB1LF_0LG1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_0LC0LA_1RA0RB_0LA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_0RC0RA_1LA0LB_0RA1LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LG_0LE0LD_0LF1LC_1RF0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RG_0RE0RD_0RF1RC_1LF0LG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_09 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_1LE1RE_1LA1RA_1LG1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0RG_1RE1LE_1RA1LA_1RG1LD_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD1RC_1LB1LE_1RF0LF_0RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD1LC_1RB1RE_1LF0RF_0LG0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3271_11 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1RE0RC_1LF0LE_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD1LG_1LE0LC_1RF0RE_1LA0RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0RA_1LE---_1LF1RA_1LB0LE_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0LA_1RE---_1RF1LA_1RB0RE_0RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_13 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1RC_1LE1LD_1RA0LC_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD1LC_1RE1RD_1LA0RC_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_14 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1LE_1RG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1RE_1LG1RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_15 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3271_16 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LC_0RE0LC_0LD1RA_1LE1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RC_0LE0RC_0RD1LA_1RE1LF_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_17 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LB_1LE1LC_0RF0LB_---1RA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD1RB_1RE1RC_0LF0RB_---1LA_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_18 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RF_1LE1LC_0RG1LB_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LF_1RE1RC_0LG1RB_0LA0RD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_19 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1LE_0LE0RE_1RF0LC_0RB1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1RE_0RE0LE_1LF0RC_0LB1LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_20 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1RD_1LE0RA_1LF0LE_1RD0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD1LD_1RE0LA_1RF0RE_1LD0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_21 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1LC_1LE0RF_1RA1LF_1LE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1RC_1RE0LF_1LA1RF_1RE0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_22 : ~halts (TM_from_str "1RB0RG_1LB1RC_0LD1RD_1LE0RA_0LA0LF_0LA1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_0RD1LD_1RE0LA_0RA0RF_0RA1RE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_23 : ~halts (TM_from_str "1RB0RG_1LC---_1RG0RD_1LF0LE_1LD0LA_0RG1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LG0LD_1RF0RE_1RD0RA_0LG1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3271_24 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF0LD_1LE0LA_1LC1LA_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RF0RD_1RE0RA_1RC1RA_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
