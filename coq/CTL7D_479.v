(* CTL7D_479.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 479) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_00 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RF_1LE0RG_0LA1LF_0LE0LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LF_1RE0LG_0RA1RF_0RE0RD_1LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_01 : ~halts (TM_from_str "1RB0LA_0RC0LE_0RD1RA_1RE1LB_1LB1LF_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0LD1LA_1LE1RB_1RB1RF_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_02 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LC1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RC1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_03 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RF0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LF0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_04 : ~halts (TM_from_str "1RB0LA_0RC0RG_0RD1RA_1LE1RD_0LF0LA_1RD---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0LD1LA_1RE1LD_0RF0RA_1LD---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_05 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RD_1LE0RG_1RF0LC_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_0RD1LD_1RE0LG_1LF0RC_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_479_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_0LE---_0LD1RF_1LA0RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_0RE---_0RD1LF_1RA0LG_0LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_07 : ~halts (TM_from_str "1RB0LA_1LC0LA_1LF1RD_---0RE_0RB1RA_1LG0LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RA_1RF1LD_---0LE_0LB1LA_1RG0RD_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RA1LD_0RE1LE_1RA0LF_1RA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LA1RD_0LE1RE_1LA0RF_1LA1RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_479_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_1LC1LF_0RB1RE_0LG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0RD_1RC1RF_0LB1LE_0RG1RC_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD0LC_1LE1LG_1RB0RF_1RA---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD0RC_1RE1RG_1LB0LF_1LA---_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_11 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD0LC_0LE0LD_1RE0RF_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD0RC_0RE0RD_1LE0LF_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_12 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD0RC_0RE0LE_0LF0RE_1LG---_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD0LC_0LE0RE_0RF0LE_1RG---_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1RF0LE_1RD0RF_0LC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1LF0RE_1LD0LF_0RC1RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_14 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RE1LA_0RF1RA_1RB1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LE1RA_0LF1LA_1LB1LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_15 : ~halts (TM_from_str "1RB0LA_1RC1LC_1RD0RE_0LE0RG_---0LF_1RA1LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1LD0LE_0RE0LG_---0RF_1LA1RF_0LF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_16 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD0RC_1LA0LG_1LF1LE_1RA---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD0LC_1RA0RG_1RF1RE_1LA---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_17 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RA_0RE1LD_1RB0LF_1LB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LA_0LE1RD_1LB0RF_1RB1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_18 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LB_1LE---_1RB1LG_0RG1LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RB_1RE---_1LB1RG_0LG1RF_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_19 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LD1LB_0RE0LA_1RG1RF_0RD1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RD1RB_0LE0RA_1LG1LF_0LD1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_20 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0LG_0RE0LA_1RF1RG_1LG0LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_0LD0RG_0LE0RA_1LF1LG_1RG0RA_1RC0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_479_21 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE0LG_1LF0LF_1LA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE0RG_1RF0RF_1RA0RD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_479_22 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD0RB_1LE1LG_1LA0LC_1LC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD0LB_1RE1RG_1RA0RC_1RC0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_23 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RB_1LE0RC_1LA0LC_0LG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LB_1RE0LC_1RA0RC_0RG0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_479_24 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0RD_0LE0RG_1RF0LF_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0LD_0RE0LG_1LF0RF_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
