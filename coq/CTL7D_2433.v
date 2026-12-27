(* CTL7D_2433.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_00 : ~halts (TM_from_str "1RB0LE_0LC1LG_---1RD_1LA1RF_1RF0LF_0RD0LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_---1LD_1RA1LF_1LF0RF_0LD0RC_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE1RD_0RC---_1LA0LA_1LF0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RE1LD_0LC---_1RA0RA_1RF0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LC_0RE0LF_1RF1RB_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD1RC_0LE0RF_1LF1LB_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2433_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LB1RC_1LA1RB_0LB1LF_1LG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RB1LC_1RA1LB_0RB1RF_1RG0RB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2433_04 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0LA_1LB0RD_1LF0LC_1LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0RA_1RB0LD_1RF0RC_1RG0RC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_1RE0RF_1LC0LA_1LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_1LE0LF_1RC0RA_1RB0RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0LG_1LA1LE_1LF1LG_0LC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0RG_1RA1RE_1RF1RG_0RC0RC_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0LF_1LA0LD_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LF_1RE0RF_1RA0RD_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC0LF_0RF1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC0RF_0LF1RG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RC_1LA0LF_1LF---_0RD0LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LC_1RA0RF_1RF---_0LD0RG_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1RE0LA_1LA0LF_1LE0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LG_1LE0RA_1RA0RF_1RE0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RE_1LF1LC_0LB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LE_1RF1RC_0RB0RD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1RA_1LD0LA_1LA0LF_1RD0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD1LA_1RD0RA_1RA0RF_1LD0RG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LA1RA_1LC0RF_1LG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RA_1RA1LA_1RC0LF_1RG1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RA_0LB1RF_0LA1LA_1RG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LA_0RB1LF_0RA1RA_1LG---_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_15 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0LB_1LE0RB_1LF1LD_0RF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1LD0RB_1RE0LB_1RF1RD_0LF0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_16 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1LE_0LA1LB_0RF0LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1RE_0RA1RB_0LF0RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_17 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LB_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_0RA1RB_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RA_0LA---_1LF1RE_1RF1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LA_0RA---_1RF1LE_1LF1RG_1RD1RA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_19 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LF_1LA1LF_1RA1LD_0LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0RF_1RA1RF_1LA1RD_0RG0LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_20 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LB1RD_1LE0RB_1LF1LD_0RF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RB1LD_1RE0LB_1RF1RD_0LF0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_21 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1LG_1LE0RB_1LF1LD_0LA0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD1RG_1RE0LB_1RF1RD_0RA0RF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_22 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LD_1LA0RD_1LC0LF_1LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0RD_1RA0LD_1RC0RF_1RG0LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LC1LD_1LE---_1LA1LG_0RB0RA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RC1RD_1RE---_1RA1RG_0LB0LA_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2433_24 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LE1LB_0LG1LF_1LE0RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1RE1RB_0RG1RF_1RE0LB_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
