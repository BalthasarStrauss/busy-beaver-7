(* CTL7D_1368.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1368) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1368_00 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LF_0RA0LE_0RF1LE_1LG1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RF_0LA0RE_0LF1RE_1RG1RC_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_01 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_02 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_03 : ~halts (TM_from_str "1RB1RA_1RC0RC_1RD0RE_1LE1LD_1LA0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1LD0LE_1RE1RD_1RA0RF_1RE0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_04 : ~halts (TM_from_str "1RB1RA_1RC0RC_1RD0RE_1LE1LD_1LA0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1LD0LE_1RE1RD_1RA0RF_1RE1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_05 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB0RA_1RA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_06 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB0RA_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_07 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB1LF_1RA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_08 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB1LF_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_09 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD1LC_0LE1LC_1RF1LG_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD1RC_0RE1RC_1LF1RG_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_10 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD1LC_1LE1LC_1LF0RA_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD1RC_1RE1RC_1RF0LA_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_11 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD1LC_1LE1LC_1LF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD1RC_1RE1RC_1RF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_12 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD1LC_1LE1LC_1RF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD1RC_1RE1RC_1LF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_13 : ~halts (TM_from_str "1RB1RA_1RC0RE_0LD0LC_1RE0RC_1LF1RA_1LG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0RD0RC_1LE0LC_1RF1LA_1RG0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_14 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD---_1RE0RE_0LF0LE_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD---_1LE0LE_0RF0RE_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_15 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD0LC_1LE1RE_1LF1RA_1LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD0RC_1RE1LE_1RF1LA_1RC0RG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_16 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LD_1LA0LC_1RF0RG_1RD1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RD_1RA0RC_1LF0LG_1LD1LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1368_17 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_1LD0LF_1LG1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_0LA0RC_1RD0RF_1RG1RE_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1368_18 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_1LD0LF_1LG1LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_0LA0RC_1RD0RF_1RG1RE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_19 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1LA0LD_1RF1RG_1RC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_1RA0RD_1LF1LG_1LC1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_20 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_0RF1LC_0RD0LC_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_0LF1RC_0LD0RC_1LC1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_21 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_1LG0RC_1LF0RA_0LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_1RG0LC_1RF0LA_0RC0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_22 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LA_1LE1LD_1RA0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD0RA_1RE1RD_1LA0RF_---1RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_23 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LA_1LE1LD_1RA0LF_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD0RA_1RE1RD_1LA0RF_---1RG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1368_24 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD1LG_1LE0RA_1LB1LF_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD1RG_1RE0LA_1RB1RF_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
