(* CTL7D_3346.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3346) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA1LC_1RG1RF_---0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA1RC_1LG1LF_---0LB_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1RE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1LE1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3346_02 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RA1LD_1RE0LA_1RF0RF_0LC1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LA1RD_1LE0RA_1LF0LF_0RC1LE_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3346_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RE_0LE1RF_1LA0LC_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LE_0RE1LF_1RA0RC_0LG0LF_1LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_04 : ~halts (TM_from_str "1RB0LA_1RC0LE_1LD1RA_1LE0LD_1RF1LG_0RB1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1RD1LA_1RE0RD_1LF1RG_0LB1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1LB_0LE0RF_1RA1LE_0LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1RB_0RE0LF_1LA1RE_0RG1LF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3346_06 : ~halts (TM_from_str "1RB0LA_1RC1LA_0RD1RE_0LE0RF_1LA0RA_1LG0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_0LD1LE_0RE0LF_1RA0LA_1RG0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3346_07 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RD_1RG0LE_1RF1LE_0RA1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LD_1LG0RE_1LF1RE_0LA1RD_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_08 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD---_0RE0RE_1LE1RF_0RG0LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD---_0LE0LE_1RE1LF_0LG0RB_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_1LE0RA_0LF0LE_0RA1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_1RE0LA_0RF0RE_0LA1RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_10 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF0LD_1LE---_1LC0LE_0RG0RC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF0RD_1RE---_1RC0RE_0LG0LC_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_11 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1LB0LG_1LG0RF_1RD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_1RD1LE_1RB0RG_1RG0LF_1LD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LB1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_13 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LA0RA_1LE1RG_0LF0LE_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RA0LA_1RE1LG_0RF0RE_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_14 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RF_1LE0LG_0LA1LC_1LG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0LF_1RE0RG_0RA1RC_1RG1LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_15 : ~halts (TM_from_str "1RB0LB_1LC---_1LG0LD_1RE0LC_0RF0RD_1RG0RE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RG0RD_1LE0RC_0LF0LD_1LG0LE_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_16 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE1LA_0LA0LB_0RG1RF_0RC---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LE1RA_0RA0RB_0LG1LF_0LC---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_17 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RC1LD_1LA---_0RA1LF_1RG0RB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_0LC1RD_1RA---_0LA1RF_1LG0LB_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_18 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LB_0RA1RE_1RC1RG_1RF1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RB_0LA1LE_1LC1LG_1LF1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_19 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RD1LC_1RG0LE_1RF1LA_0RD---_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0LD1RC_1LG0RE_1LF1RA_0LD---_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_20 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF1LA_0RA0LE_1RA1LG_1LE1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RF1RA_0LA0RE_1LA1RG_1RE1RF_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_21 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_0RC1RG_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_22 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE1LF_1RB0LF_1RG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE1RF_1LB0RF_1LG0RA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_23 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG1LD_0RE---_1LF1RF_0LG0RE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG1RD_0LE---_1RF1LF_0RG0LE_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3346_24 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LA0LC_0RB1RE_0RF0RF_0LF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RA0RC_0LB1LE_0LF0LF_0RF0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
