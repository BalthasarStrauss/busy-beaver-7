(* CTL7D_700.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 700) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1RD_1LE1LD_1RA0LB_0RG1LE_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1LD_1RE1RD_1LA0RB_0LG1RE_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_01 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LG0LD_1LE0LC_1RA1LC_0RE0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_0RG0RD_1RE0RC_1LA1RC_0LE0LC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_700_02 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD0LB_1RE---_1RG1RF_1LG0RE_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD0RB_1LE---_1LG1LF_1RG0LE_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_03 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_1RE0LE_1RB1LD_1RC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_1LE0RE_1LB1RD_1LC1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_04 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LB_0LB1RE_0RA0LB_0RG---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LD0RB_0RB1LE_0LA0RB_0LG---_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_05 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LB_0LB1RE_0RA0LE_0RG---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LD0RB_0RB1LE_0LA0RE_0LG---_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_06 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LB_0LB1RE_0RA1LG_0RG---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LD0RB_0RB1LE_0LA1RG_0LG---_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_07 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RE0RD_1LF1LB_1RA1LA_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LE0LD_1RF1RB_1LA1RA_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RG0LD_1RE0LE_0RF1LC_0LC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LG0RD_1LE0RE_0LF1RC_0RC1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_---0LD_0LE0LA_1RF1LD_0RG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---0RD_0RE0RA_1LF1RD_0LG1LG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_10 : ~halts (TM_from_str "1RB0RF_1LC0LB_---1LD_1RE0LG_1LG0RF_1RA0RD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---1RD_1LE0RG_1RG0LF_1LA0LD_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LA0RD_---1RE_1LF0RG_0LB0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RA0LD_---1LE_1RF0LG_0RB0RE_0LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_12 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_0RE0LD_1RA---_1RD0RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RC_0LE0RD_1LA---_1LD0LG_0LC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_13 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_0RE0LD_1RA---_1RD0RG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RC_0LE0RD_1LA---_1LD0LG_0LC1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_0RE0LD_1RA---_1RD0RG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RC_0LE0RD_1LA---_1LD0LG_0LC1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_15 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_0RE1LA_1RA1RF_1RG1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RC_0LE1RA_1LA1LF_1LG1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_16 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_0RE1RA_1RA---_1RD0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RC_0LE1LA_1LA---_1LD0LG_0LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA0LD_1LE0LF_0RB0LA_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LA0RD_1RE0RF_0LB0RA_1LC0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_18 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RG1LD_0LE---_1RE1RA_0RC0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LG1RD_0RE---_1LE1LA_0LC0LG_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_19 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD0RD_0RE1LA_1LE1RA_0RD0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD0LD_0LE1RA_1RE1LA_0LD0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_20 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LC_1LE0LD_1RA0RG_0RE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RC_1RE0RD_1LA0LG_0LE1LF_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_21 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE1LD_1RB1LC_1RA1LG_0RA1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE1RD_1LB1RC_1LA1RG_0LA1RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_700_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE1RD_1LB0RD_0RA0LB_---0LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE1LD_1RB0LD_0LA0RB_---0RG_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_23 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE1RD_1LB1LD_1RA0RG_---1LC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE1LD_1RB1RD_1LA0LG_---1RC_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_700_24 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA1LD_1LE0LC_1LC1LE_1RD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA1RD_1RE0RC_1RC1RE_1LD0LG_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
