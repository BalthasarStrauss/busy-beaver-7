(* CTL7D_5578.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5578) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LG1RA_1LE0RF_---0RC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RG1LA_1RE0LF_---0LC_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LB1LE_1LG1LA_---0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RB1RE_1RG1RA_---0LC_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0LE_0RF0LC_0LD0RA_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0RE_0LF0RC_0RD0LA_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1RC_1LE0RB_1LF---_1LA0LF_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_0LD1LC_1RE0LB_1RF---_1RA0RF_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LF_0RE1LD_1RF1RB_1LC0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RF_0LE1RD_1LF1LB_1RC0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1RA_1LE0LA_0LF0RD_0RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1LA_1RE0RA_0RF0LD_0LA0LF_0RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_1LE0RA_1LF0LE_0RG1LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD---_1RE0LA_1RF0RE_0LG1RA_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5578_07 : ~halts (TM_from_str "1RB0LE_0LB0LC_0RD1LG_1LE0RF_1LC0LA_1RD1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0RC_0LD1RG_1RE0LF_1RC0RA_1LD1LF_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5578_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE1RD_0RB1RA_1LD1LF_1LA---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RE1LD_0LB1LA_1RD1RF_1RA---_1RC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5578_09 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RC_1RE0RA_1LF0LA_0LG1LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LC_1LE0LA_1RF0RA_0RG1RE_0LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF0LG_0RG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF0RG_0LG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RD_0LA0RF_1LA0LG_0RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LD_0RA0LF_1RA0RG_0LG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RA_0RE---_1LE1RF_0LC1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LA_0LE---_1RE1LF_0RC1RG_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_1LA1LF_0RB0LG_0RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LC_1RA1RF_0LB0RG_0LA0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RD_1RC1LD_0LF0LA_0LG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LD_1LC1RD_0RF0RA_0RG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RF_1LA---_0LE1RA_1LF0RB_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LF_1RA---_0RE1LA_1RF0LB_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_16 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RC_1LB0RG_0RB0LF_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LC_1RB0LG_0LB0RF_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_17 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD1RA_1LA1LF_1LB1LA_0RF0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0RD1LA_1RA1RF_1RB1RA_0LF0LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC1RD_0RF0LA_0RD1LA_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RC1LD_0LF0RA_0LD1RA_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LF_0RE0RC_1LF1LC_1LA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RF_0LE0LC_1RF1RC_1RA0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_21 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_1RB0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_22 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LG_1LE1RF_0LA0LD_0RC0RF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RG_1RE1LF_0RA0RD_0LC0LF_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_23 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_0RB0LE_0LA0LC_0RB1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_0LB0RE_0RA0RC_0LB1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5578_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LD1LA_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RD1RA_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
