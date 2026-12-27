(* CTL7D_2497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_00 : ~halts (TM_from_str "1RB0LF_1LC1LG_---0LD_1RE1LB_1RA0RG_0LG1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_---0RD_1LE1RB_1LA0LG_0RG1RF_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RD_1RB1RE_1LF0RC_1RA0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LD1LD_1LB1LE_1RF0LC_1LA0RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RD_1LE0RE_0LA1RG_0LA0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LD_1RE0LE_0RA1LG_0RA0RD_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_0LE1LC_1RF0LD_0RE1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_0RE1RC_1LF0RD_0LE1LG_1RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_0LE0LD_1LF1RB_0LA1LF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LG_0RE0RD_1RF1LB_0RA1RF_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_05 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RF_1RE0RA_1LF---_1RG1LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LF_1LE0LA_1RF---_1LG1RA_1LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_0LB0LD_1RE1LC_1RA1RG_1RE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0RB0RD_1LE1RC_1LA1LG_1LE1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RB_1LE1RA_---0LA_1LD0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LB_1RE1LA_---0RA_1RD0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LA_1LA0LD_1LF1RE_0LG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RA_1RA0RD_1RF1LE_0RG1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_0LE0LB_1LF0RE_1LA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_0RE0RB_1RF0LE_1RA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_10 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_1LA1LC_1LB---_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_1RA1RC_1RB---_0LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD---_1RE0RE_0LA0RG_0LE1LF_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD---_1LE0LE_0RA0LG_0RE1RF_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_12 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RA_1RE0LB_1LA1LE_---1LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LA_1LE0RB_1RA1RE_---1RG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RD_0RB1LE_0RF0LC_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1LD_0LB1RE_0LF0RC_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2497_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RB_1LE0LE_1LB0LC_1LA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LB_1RE0RE_1RB0RC_1RA1LG_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0LF_1RE1LD_1RA0RA_1LF0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0RF_1LE1RD_1LA0LA_1RF0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_16 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RA---_1RD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_17 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RB1RD_1RE---_1RF1RE_1LA0RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LB1LD_1LE---_1LF1LE_1RA0LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_18 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1LE---_1LF1RF_0LA1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1RE---_1RF1LF_0RA1RF_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_19 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1LC_1LE0LA_1LF1RD_1LB1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1RC_1RE0RA_1RF1LD_1RB1RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_20 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0RG_1LE0LA_1RB0LF_1LA---_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0LG_1RE0RA_1LB0RF_1RA---_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_21 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_22 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA1LD_0LE0RA_1LF0LA_0RB---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LA1RD_0RE0LA_1RF0RA_0LB---_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LB_1RB1LF_1LB0RA_0LG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RB_1LB1RF_1RB0LA_0RG---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2497_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD1LC_0RE---_1LA1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD1RC_0LE---_1RA1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
