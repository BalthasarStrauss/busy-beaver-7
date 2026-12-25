(* CTL7D_846.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 846) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_1LE1RD_1LA1LF_1LG1RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_1RE1LD_1RA1RF_1RG1LA_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_846_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LA0LA_1LC0LB_1RG1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RA0RA_1RC0RB_1LG1LB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1RE---_1LA1LF_1LE0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1LE---_1RA1RF_1RE0RA_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RA_1RE---_1LF0RA_1LA0LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0LA_1LE---_1RF0LA_1RA0RG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LA_1LE1RD_1LF1LC_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RA_1RE1LD_1RF1RC_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RF_1RA1LE_0LD0LE_1RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LF_1LA1RE_0RD0RE_1LC0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LD_0RA1LA_1LB1LF_0RB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RD_0LA1RA_1RB1RF_0LB0RG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_1RE1LA_1LF0RA_0LC1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_1LE1RA_1RF0LA_0RC1RE_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_1RB0LA_1RC0LC_0RG---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_1LB0RA_1LC0RC_0LG---_1RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC1LA_1RA0LA_0RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LC1RA_1LA0RA_0LG1LE_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RF_---1LA_1RF0LF_1LD0RG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LF_---1RA_1LF0RF_1RD0LG_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0RA_0LE0LF_0LA1RD_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE0LA_0RE0RF_0RA1LD_0LD1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1RF_1LE1RG_1LB0LB_1RD---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD1LF_1RE1LG_1RB0RB_1LD---_0LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_846_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD1RG_0LE1LD_1RF1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD1LG_0RE1RD_1LF1RE_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_15 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RF_1LE1RA_0LF1LA_1RG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LF_1RE1LA_0RF1RA_1LG0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_16 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LG_1LF0RE_0RD1LC_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RG_1RF0LE_0LD1RC_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_17 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0LF_1LD1RA_1RC0LA_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD0RF_1RD1LA_1LC0RA_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LC_1RB1LA_1LC0LG_1LD0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RC_1LB1RA_1RC0RG_1RD0LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_20 : ~halts (TM_from_str "1RB0LF_0LC---_1RE1RD_0RC1LF_1LD0RF_0LG0RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LE1LD_0LC1RF_1RD0LF_0RG0LA_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_21 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RE1RD_1RC0RA_0LB0RG_1RG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LE1LD_1LC0LA_0RB0LG_1LG1RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_22 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RF1RD_1LE1RG_0LB1LB_1RC---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RE_0LF1LD_1RE1LG_0RB1RB_1LC---_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_23 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0LC1RG_1RF1RA_1LC1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_0RC1LG_1LF1LA_1RC1RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_846_24 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA1LG_0RC0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA1RG_0LC0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
