(* CTL7D_5125.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5125) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RG1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LG1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA1LD_1RC1LE_0LC0LE_---0RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA1RD_1LC1RE_0RC0RE_---0LG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB1LD_---0RA_1RA0RB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB1RD_---0LA_1LA0LB_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LC1LD_1LE0LD_1RA---_0RB0RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0RC1RD_1RE0RD_1LA---_0LB0LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_04 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RD0LC_1RE0LE_1RC1LF_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LD0RC_1LE0RE_1LC1RF_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5125_05 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LG_1LE0LD_1RA1RE_1RG0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RG_1RE0RD_1LA1LE_1LG0LE_1RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_1LE0LB_0RE1LB_0LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_1RE0RB_0LE1RB_0RC0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD0RC_1LE0LG_1LA---_0LD0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0LD0LC_1RE0RG_1RA---_0RD0RC_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1RF_1LE0RF_1LF0LC_1RD0RA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1LF_1RE0LF_1RF0RC_1LD0LA_0RE1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_09 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RC_0LE0LC_1LA0LF_0RB0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LC_0RE0RC_1RA0RF_0LB0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_10 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LB_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RB_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_11 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RD1LA_1LD1LE_1RF0RA_---0RD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LD1RA_1RD1RE_1LF0LA_---0LD_0LD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5125_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LE_1RB1LF_1LC0LE_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0RE_1LB1RF_1RC0RE_1LE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE1RD_1RF0RB_1LE1LA_---1LE_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE1LD_1LF0LB_1RE1RA_---1RE_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE1RD_1RF0RB_1LE1LA_---1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE1LD_1LF0LB_1RE1RA_---1RE_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_15 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD1LC_0LE0LB_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD1RC_0RE0RB_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_16 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA0LG_1LF1LE_1LB0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA0RG_1RF1RE_1RB0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_17 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA0LG_1LF1LE_1LC0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA0RG_1RF1RE_1RC0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5125_18 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RG0LD_0LE1LF_1RA1LC_1LC---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LG0RD_0RE1RF_1LA1RC_1RC---_0LE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5125_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LB_1RE---_0RA1RF_0RE0LA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RB_1LE---_0LA1LF_0LE0RA_1LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5125_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LB_1RE---_0RA1RF_0RE1RE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RB_1LE---_0LA1LF_0LE1LE_1RE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_21 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LD1LC_1LE0LC_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RD1RC_1RE0RC_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_22 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RF0LD_1LE0LC_0LC0LD_0RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LF0RD_1RE0RC_0RC0RD_0LA0LD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LF_1RA1LE_0LE0RC_1LC0LC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RF_1LA1RE_0RE0LC_1RC0RC_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5125_24 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RF_1LE1LB_0LB1RC_---1RA_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LF_1RE1RB_0RB1LC_---1LA_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
