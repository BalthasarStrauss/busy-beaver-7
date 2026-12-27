(* CTL7D_5944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_00 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE1RG_0RF0RE_0RB1LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE1LG_0LF0LE_0LB1RG_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_01 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1RA_0RE0RD_0RC1LB_0LG1LA_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF1LA_0LE0LD_0LC1RB_0RG1RA_1RD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_02 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_1RA1LF_0LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_1LA1RF_0RG1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_03 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RC0LG_0RD1LF_0LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LC0RG_0LD1RF_0RG1RB_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_04 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LC1RA_1LE0RE_1LD0RF_0RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RC1LA_1RE0LE_1RD0LF_0LG0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_05 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_1LD0RE_---0RF_1LA0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_1RD0LE_---0LF_1RA0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_06 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RA_0RC0RB_0LF1LG_1LB1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LA_0LC0LB_0RF1RG_1RB1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1RE---_1LF0RG_1LE0RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1LE---_1RF0LG_1RE0LE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB1LD_1RA0LE_0RC1LF_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB1RD_1LA0RE_0LC1RF_1RF1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_09 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RD1LD_1RE0LF_1RA0LB_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1LD1RD_1LE0RF_1LA0RB_---0RG_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_10 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RD1LD_1RE0LF_1RA0LB_---0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1LD1RD_1LE0RF_1LA0RB_---0RG_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_11 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RB0LD_1LE1LG_1LC1RA_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1LB0RD_1RE1RG_1RC1LA_1RA0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_12 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RA_1LE0LD_1RC1LF_0LG1RD_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0LA_1RE0RD_1LC1RF_0RG1LD_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_13 : ~halts (TM_from_str "1RB1RE_1LB0LC_0RD1LF_1RA0RB_1LD0LG_1LC0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0LD1RF_1LA0LB_1RD0RG_1RC0RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LF0LD_1RA0RD_0RB0LB_1LG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RF0RD_1LA0LD_0LB0RB_1RG---_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_15 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RB0LD_1LE1LG_1LC1RA_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LB0RD_1RE1RG_1RC1LA_1RA0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LB1LF_1RA0RB_0LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RB1RF_1LA0LB_0RG0RC_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF0LA_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_0LF0RA_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE1LD_0LC0RG_1RA0LF_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RE1RD_0RC0LG_1LA0RF_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_19 : ~halts (TM_from_str "1RB1RE_1LC1RE_---1LD_1RE1LG_1RA0LF_0RE1LF_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_---1RD_1LE1RG_1LA0RF_0LE1RF_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_20 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LD0LB_0RE0LF_0RA---_1RG1LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0RD0RB_0LE0RF_0LA---_1LG1RC_1LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5944_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0RE1LF_---1RC_1RG0LB_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0LE1RF_---1LC_1LG0RB_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0RD_0LB1RC_0RB0LB_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0LD_0RB1LC_0LB0RB_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_23 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LG1LD_1LE1RE_0RA0RF_---1RB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RG1RD_1RE1LE_0LA0LF_---1LB_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5944_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RE0LD_0LB0LC_0RF1LF_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LE0RD_0RB0RC_0LF1RF_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
