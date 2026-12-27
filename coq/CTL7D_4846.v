(* CTL7D_4846.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4846) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_01 : ~halts (TM_from_str "1RB0LB_0LC0LA_---1LD_0RE0LA_1RF1LE_1RG0RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_---1RD_0LE0RA_1LF1RE_1LG0LE_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_02 : ~halts (TM_from_str "1RB0LB_0LC0LA_---1LD_1RE0LA_1RG0RF_1RE1LD_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_---1RD_1LE0RA_1LG0LF_1LE1RD_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RA1LD_1LE0LF_0RF0RC_1RF1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LA1RD_1RE0RF_0LF0LC_1LF1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RA1LD_1RE0LF_0RF1LE_1RF1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LA1RD_1LE0RF_0LF1RE_1LF1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_05 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_0RE1LG_1RF1LE_---1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_0LE1RG_1LF1RE_---1LG_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_06 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RC1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LC1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_07 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1RE1LF_1RG1RF_1LA0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE1RD_1LE1RF_1LG1LF_1RA0LC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RC_1LE1LA_1RF0LE_1RF0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LC_1RE1RA_1LF0RE_1LF0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4846_09 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA1LF_1LE0RA_1RA1LC_---1LG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA1RF_1RE0LA_1LA1RC_---1RG_1LG0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LA1LE_0RF1LG_---0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RA1RE_0LF1RG_---0LA_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_11 : ~halts (TM_from_str "1RB0LB_1LC---_0LD0LC_1LE0LA_0RF0RA_1LB0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_0RD0RC_1RE0RA_0LF0LA_1RB0LG_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE1RF_---0LF_1LF0RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE1LF_---0RF_1RF0LG_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LD_1RA0LF_0RF---_1RG0LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RD_1LA0RF_0LF---_1LG0RC_0RG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RE1LD_1LC0LC_0RA1RF_1RG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LE1RD_1RC0RC_0LA1LF_1LG0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_15 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD0RE_0LG0LA_0RF---_1RG0LA_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD0LE_0RG0RA_0LF---_1LG0RA_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_16 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_1RB1LA_---1RF_1LF0LG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_1LB1RA_---1LF_1RF0RG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_17 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RE_0RB1LA_1LF0LD_1LG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LE_0LB1RA_1RF0RD_1RG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_18 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RE_0RB1LA_1LF0LD_1RG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LE_0LB1RA_1RF0RD_1LG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_19 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RA_0LE---_0LA1RF_1LB0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0LA_0RE---_0RA1LF_1RB0LG_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_20 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0RE_0LA1LE_1LC1RF_0LD0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0LE_0RA1RE_1RC1LF_0RD0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_21 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1RB_0LE1LE_0RF0LD_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD1LB_0RE1RE_0LF0RD_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_22 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RA_0RE0LA_1RF0LE_1LF1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0LA_0LE0RA_1LF0RE_1RF1RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4846_23 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1LB1RE_0RD0RC_1LB0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LF_1RB1LE_0LD0LC_1RB0LG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4846_24 : ~halts (TM_from_str "1RB0LC_0LB1RC_0LD0RG_1RE1LD_1RA1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_0RD0LG_1LE1RD_1LA1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
