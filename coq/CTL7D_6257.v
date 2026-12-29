(* CTL7D_6257.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6257) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LB0RD_0RE0RC_1LE0RF_0LG0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RB0LD_0LE0LC_1RE0LF_0RG0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RD_1LB1LE_1LG0RF_0RD0RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LD_1RB1RE_1RG0LF_0LD0LF_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RB_0LE0RB_1LG1LA_1RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LB_0RE0LB_1RG1RA_1LG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD---_0LD1RA_1LE0RF_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD---_0RD1LA_1RE0LF_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_04 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RC_1RE0LE_1LE0LF_0LG1LA_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LC_1LE0RE_1RE0RF_0RG1RA_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_05 : ~halts (TM_from_str "1RB---_1LC0RB_0RD1LA_1LE1RD_1RC1LF_0RD1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LD1RA_1RE1LD_1LC1RF_0LD1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1RC_1LE0LG_0RF1LD_0RA1RG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LD1LC_1RE0RG_0LF1RD_0LA1LG_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_07 : ~halts (TM_from_str "1RB---_1LC1RF_0RF1LD_0LE0LA_0LB1LF_0LG0RC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF1RD_0RE0RA_0RB1RF_0RG0LC_0LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LC0RB_0RE0RB_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RC0LB_0LE0LB_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_09 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LC_0RE0RD_0RF1LA_1LG0RA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1RC_0LE0LD_0LF1RA_1RG0LA_0RG1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_10 : ~halts (TM_from_str "1RB---_1RC1LF_1LC0RD_---1LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RC0LD_---1RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_11 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RC_1RE0LE_1LE0LF_0LF0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LC_1LE0RE_1RE0RF_0RF0RG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_12 : ~halts (TM_from_str "1RB0LA_0RC0LC_0LD0RG_1LE0RG_1LC1LF_0RA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_0RD0LG_1RE0LG_1RC1RF_0LA---_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1LB_1LE---_0RF0LB_0RG1RE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1RB_1RE---_0LF0RB_0LG1LE_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_14 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LB0RD_0RE1RG_1LF0LA_0LE---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RB0LD_0LE1LG_1RF0RA_0RE---_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_15 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA1RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_16 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_0LE1LB_0LF1RG_0RF1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_0RE1RB_0RF1LG_0LF1LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0LF_0RE1LD_0LG1RB_---0RB_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0RF_0LE1RD_0RG1LB_---0LB_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LF1RB_1LF0RE_0RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LE_0RF1LB_1RF0LE_0LG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6257_19 : ~halts (TM_from_str "1RB0LE_0LB0LC_0RD1LG_1LE1LC_0RF0LA_1RD1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0RC_0LD1RG_1RE1RC_0LF0RA_1LD1LF_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_20 : ~halts (TM_from_str "1RB0LE_0LB1RC_1LD1RF_1LE0LD_0RC1LG_0LF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1RD1LF_1RE0RD_0LC1RG_0RF0LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_21 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LA_1LE---_0LF0RB_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RA_1RE---_0RF0LB_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6257_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LF_0RB1LE_0RE0LC_0LG0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RF_0LB1RE_0LE0RC_0RG0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_23 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RF_1RB0LA_0LC1LA_0RG---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1LF_1LB0RA_0RC1RA_0LG---_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6257_24 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LD0LB_0RE0LF_1RA0RG_1RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0RD0RB_0LE0RF_1LA0LG_1LE1LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
