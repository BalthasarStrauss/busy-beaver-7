(* CTL7D_6170.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6170) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_1LF0RE_1RB---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LE_1RB1RE_1RF0LE_1LB---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_0LE0LC_0RA0LF_0LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_0RE0RC_0LA0RF_0RG0LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_0RB1LF_0LG0LB_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_0LB1RF_0RG0RB_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_0RB1LF_0LG0LB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_0LB1RF_0RG0RB_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LE_0RA1LD_0LG1LF_1RD1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RE_0LA1RD_0RG1RF_1LD1RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_05 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1RA1RB_---1LF_1LC0LA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1LA1LB_---1RF_1RC0RA_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA1LF_0RA0LB_1RC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LF_0RA1RF_0LA0RB_1LC1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0LF_1LE---_0RA1LC_1LG0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0RF_1RE---_0LA1RC_1RG0RE_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6170_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RD_1LA---_1LF0LE_0RG0LA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LD_1RA---_1RF0RE_0LG0RA_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_09 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG0RD_0RE0LB_1LF0RC_1RD---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG0LD_0LE0RB_1RF0LC_1LD---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0RD_1LE1RC_0LF0RG_0RF1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0LD_1RE1LC_0RF0LG_0LF1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_11 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_0LD1LA_1LF0RB_1RA0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_0RD1RA_1RF0LB_1LA0RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LC1RD_---1LA_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RC1LD_---1RA_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_13 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RC_1LE0LB_1LF---_0LG1LB_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD1LC_1RE0RB_1RF---_0RG1RB_1LE1RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_14 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD0RG_0LE0RG_1LF---_0LB0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD0LG_0RE0LG_1RF---_0RB0LC_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_15 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RE1RF_1RA0RE_0RG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LE1LF_1LA0LE_0LG1RB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_16 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RG_1LD1RE_0RB1LA_0LF1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LG_1RD1LE_0LB1RA_0RF1LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_17 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LC1RD_1RE1LD_0LG1RA_0RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RC1LD_1LE1RD_0RG1LA_0LA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6170_18 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_19 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RA0LF_1LA1LF_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LA0RF_1RA1RF_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_20 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0LD_1LE0RE_1RB1RF_1LA1RE_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_---0RD_1RE0LE_1LB1LF_1RA1LE_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_21 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RC0LE_0RD0LD_1RB---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LF_0LC0RE_0LD0RD_1LB---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_22 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD---_1LD1LE_0RA1RF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD---_1RD1RE_0LA1LF_0LB0LF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6170_23 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RG_1LA1LE_0RE0LF_1LG---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_0RD0LG_1RA1RE_0LE0RF_1RG---_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6170_24 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LA_0RB0LE_0LF0LD_0RC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RA_0LB0RE_0RF0RD_0LC0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
