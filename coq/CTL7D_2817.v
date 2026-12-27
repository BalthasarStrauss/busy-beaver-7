(* CTL7D_2817.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2817) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0RA_0LE---_1LF1RB_1LG0LF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0LA_0RE---_1RF1LB_1RG0RF_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_01 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RD_0LE0LF_1RF1RC_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LD_0RE0RF_1LF1LC_1LG0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_02 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD1LD_0RE1LA_1LE1LC_0RG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD1RD_0LE1RA_1RE1RC_0LG0RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RD_0LE0RF_1RC0LC_1LA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1LD_0RE0LF_1LC0RC_1RA1RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2817_04 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_0LE1LG_1RA1LC_0LA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_0RE1RG_1LA1RC_0RA1LD_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_05 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_1LE1LD_0LG1RA_0LA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_1RE1RD_0RG1LA_0RA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_06 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LG_1RE---_1RF1RB_0LA1LF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD1RG_1LE---_1LF1LB_0RA1RF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LG0RD_1LE1RE_1LA1RG_1LA0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0RG0LD_1RE1LE_1RA1LG_1RA0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_08 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LB_0RE1LF_1LD1RD_0LC0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RD1RB_0LE1RF_1RD1LD_0RC0LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_09 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LE0RD_1RA1LB_1RA0LA_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_0RE0LD_1LA1RB_1LA0RA_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_10 : ~halts (TM_from_str "1RB0LF_1LC0LC_0RA0LD_1LE0RB_1LB0RF_1RG0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_0LA0RD_1RE0LB_1RB0LF_1LG0LC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_11 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LA0LD_0LB1RC_---1RF_0RG1RB_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RA0RD_0RB1LC_---1LF_0LG1LB_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE0RD_---1RE_1LA0LE_1LE0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE0LD_---1LE_1RA0RE_1RE0LG_1LF0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_1RB1RE_1RF1LC_1RG0LG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_1LB1LE_1LF1RC_1LG0RG_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1LB_0LF1LE_0LB1LD_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1RB_0RF1RE_0RB1RD_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_15 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE1LD_1LB1LC_1RA0LA_---0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_0RE1RD_1RB1RC_1LA0RA_---0LG_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_1LE1LD_0LF1RG_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_1RE1RD_0RF1LG_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_17 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_18 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1LD_0LC1LB_0RA1LF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1RD_0RC1RB_0LA1RF_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_19 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RC_0LE1RE_0RC1LA_1LE1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LC_0RE1LE_0LC1RA_1RE1RG_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_20 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RE_0RA1LE_0LA0LD_---1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LE_0LA1RE_0RA0RD_---1RG_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RF_1LG1LE_---1LF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LF_1RG1RE_---1RF_1LB0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_0LE1RF_1LA0LE_1LE0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LG_0RE1LF_1RA0RE_1RE0RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2817_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_0RE---_1LF0LA_1LA1LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_0LE---_1RF0RA_1RA1RE_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2817_24 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LC1RD_0RE0RG_1LF0RF_1LB0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0RC1LD_0LE0LG_1RF0LF_1RB0RB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
