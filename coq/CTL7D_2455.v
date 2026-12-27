(* CTL7D_2455.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2455) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RD0LB_1RA0RE_1RD1RA_0LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LD0RB_1LA0LE_1LD1LA_0RG1RB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_01 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA1RA_1LE0RC_1RF0LF_0RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA1LA_1RE0LC_1LF0RF_0LB0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_02 : ~halts (TM_from_str "1RB1RD_1RC0LE_1RD1RA_1LB1RE_0LG0RF_1RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1LD1LA_1RB1LE_0RG0LF_1LG---_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2455_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RA_1RG1LE_1LC0LE_---0RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LA_1LG1RE_1RC0RE_---0LA_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2455_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RF_0LE1LE_1LF1LD_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LF_0RE1RE_1RF1RD_1RA0RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_05 : ~halts (TM_from_str "1RB1RD_1RC1RA_1RD0RA_0LE0LG_1LA1LF_1RC1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1LD0LA_0RE0RG_1RA1RF_1LC1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_06 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1LC_1LE1LD_1RG1RF_1RA0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RD1RC_1RE1RD_1LG1LF_1LA0RC_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LB_0LA1RA_1LF---_1LG1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0RB_0RA1LA_1RF---_1RG1RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LC_1LA0RC_1LB1LE_1LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RC_1RA0LC_1RB1RE_1RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1RC_1LA1LE_1LG1LF_1LC0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1LC_1RA1RE_1RG1RF_1RC0RD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2455_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1RB_1LA0RG_1LF0LA_0LA1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD1LB_1RA0LG_1RF0RA_0RA1RD_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_0LA0RF_0LD---_1LC0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_0RA0LF_0RD---_1RC0RE_1LA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_12 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_1RB0LF_1RG0LD_1RA1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1LA_1LB0RF_1LG0RD_1LA1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_13 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD1RF_1LB1LD_0LD0LE_1RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0RD1LF_1RB1RD_0RD0RE_1LG0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_14 : ~halts (TM_from_str "1RB1RE_0RC1RB_0RD1RG_1LD1LA_1LC0LF_1RC0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_0LD1LG_1RD1RA_1RC0RF_1LC0RE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_15 : ~halts (TM_from_str "1RB1RE_0RC1RE_1RD1LE_1RE1RB_1LC0LF_1LG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LE_1LD1RE_1LE1LB_1RC0RF_1RG0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_16 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LD_1RA1LC_0RG1LF_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RD_1LA1RC_0LG1RF_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_17 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD1LC_1RA---_1RF0RF_1RG1LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1RD1RC_1LA---_1LF0LF_1LG1RF_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_18 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LD_1LC0LC_0RG1RF_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA1RD_1RC0RC_0LG1LF_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_19 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD0LC_1LE1LB_1LF0RA_1RE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD0RC_1RE1RB_1RF0LA_1LE0LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LC_0RA0LD_1LF1RA_---0LG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RC_0LA0RD_1RF1LA_---0RG_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_21 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LB_0RA0LF_0LF1RE_0LD1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD1RB_0LA0RF_0RF1LE_0RD1RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_22 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1RA1RE_1LB0RF_0RG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1LA1LE_1RB0LF_0LG0RC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_23 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA0LC_0RF1LB_---0RB_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA0RC_0LF1RB_---0LB_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2455_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE1LD_1LC1LF_0RA1RB_0LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RE1RD_1RC1RF_0LA1LB_0RG0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
