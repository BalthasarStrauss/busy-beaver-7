(* CTL7D_3631.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3631) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_00 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0RG_1RE1RD_0RF1RG_1RG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0LG_1LE1LD_0LF1LG_1LG---_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_01 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1RG_1RE0LB_1RF1RC_1LA---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1LG_1LE0RB_1LF1LC_1RA---_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE0LF_0LA0LD_1LG0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE0RF_0RA0RD_1RG0LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LG_1LF1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RG_1RF1RF_0RA0RD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3631_04 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LF1RD_1LE0RE_0RA0LC_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1LC_0RF1LD_1RE0LE_0LA0RC_1RA1RG_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA0LD_1RE1LF_0RD0RG_1LD0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA0RD_1LE1RF_0LD0LG_1RD0RC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC1LF_0LG0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0LB1RE_1LC1RF_0RG0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LA1RF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RA1LF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB0LE_1LA0LF_---1LG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB0RE_1RA0RF_---1RG_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_1LE0LF_1LB0LA_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_1RE0RF_1RB0RA_1RG1RE_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_10 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LG1RD_1RF1RE_1LE0RC_1LG---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_0RG1LD_1LF1LE_1RE0LC_1RG---_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_1LE0RE_0RF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_1RE0LE_0LF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RD1LB_0RB0RA_1RD0LF_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0LD1RB_0LB0LA_1LD0RF_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RA1LD_1LE0LB_0LF0LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1LA1RD_1RE0RB_0RF0RG_0LA1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LF1RD_0RC1LE_---0RA_1RA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RF1LD_0LC1RE_---0LA_1LA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_15 : ~halts (TM_from_str "1RB1LA_1LC1RF_---1LD_1RC0LE_1RF0LG_0RB0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---1RD_1LC0RE_1LF0RG_0LB0LG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_16 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_1RG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_1LG1RC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3631_17 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RG_1LE0LE_1LG1LF_---0LA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LG_1RE0RE_1RG1RF_---0RA_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_18 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD1RA_1LE0LD_1LF1LE_0RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1RD1LA_1RE0RD_1RF1RE_0LB---_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3631_19 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0RF_0RE1LE_1LB0RC_1LF0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0LF_0LE1RE_1RB0LC_1RF0RA_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_20 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0RF_1LE0RD_1LB1LF_1LD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0LF_1RE0LD_1RB1RF_1RD0RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_21 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_0RA1RE_1LA1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_0LA1LE_1RA1RF_---0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_22 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1RB1RE_0LB1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1LB1LE_0RB1RF_---0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RA_---1LE_0LF0RD_1LB1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LA_---1RE_0RF0LD_1RB1RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3631_24 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RB_1LE0RD_0LF0LE_1LC0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LB_1RE0LD_0RF0RE_1RC0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
