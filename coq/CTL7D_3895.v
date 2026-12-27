(* CTL7D_3895.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3895) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_1LE---_1RF0LB_1LE1LA_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_1RE---_1LF0RB_1RE1RA_0LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_01 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LE_1LC1RF_1LC0LC_0RA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RE_1RC1LF_1RC0RC_0LA0LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RF_0LE0LF_1RA0LD_1RE0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LF_0RE0RF_1LA0RD_1LE0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_03 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD0LC_1RE0LA_0RF---_0RG0RD_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD0RC_1LE0RA_0LF---_0LG0LD_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_04 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_05 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RA1LD_1RE0LB_1RA1RF_---0LG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LA1RD_1LE0RB_1LA1LF_---0RG_0LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3895_06 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD0LB_1RE1LD_0RA1RC_0LE1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD0RB_1LE1RD_0LA1LC_0RE1RE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3895_07 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA1LD_1RE1LB_---0RF_0LD1RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA1RD_1LE1RB_---0LF_0RD1LA_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RB0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LB0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1LD_1LE1LC_0LF0LD_1LA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1RD_1RE1RC_0RF0RD_1RA---_0LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE0LD_1RA---_0RF0LB_1RG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE0RD_1LA---_0LF0RB_1LG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_---1LA_1LF1RE_0RD1LC_0LA0LE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---1RA_1RF1LE_0LD1RC_0RA0RE_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LA1LD_1RE1LC_---0RF_1RA0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RA1RD_1LE1RC_---0LF_1LA0RF_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1LD_1LE0RA_1LC0RD_1RE1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF1RD_1RE0LA_1RC0LD_1LE1RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_0LF0LE_0RC1LC_1LA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_0RF0RE_0LC1RC_1RA0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_15 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RE1RA_0RF1LG_---1RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LE1LA_0LF1RG_---1LG_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_16 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_1RE0LC_0RF1RA_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_1LE0RC_0LF1LA_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LA1RE_0RF1RG_---0LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RA1LE_0LF1LG_---0RD_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_18 : ~halts (TM_from_str "1RB1RG_1LC1LD_---0LD_0LE0LF_1LF1LE_1RA1LB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_---0RD_0RE0RF_1RF1RE_1LA1RB_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_19 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD1LB_0RF0RE_1RA1RD_0LA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD1RB_0LF0LE_1LA1LD_0RA0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_20 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_23 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3895_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RE_1RF1LC_---0LB_1LD1LA_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LE_1LF1RC_---0RB_1RD1RA_0LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
