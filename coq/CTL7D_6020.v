(* CTL7D_6020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_00 : ~halts (TM_from_str "1RB1LE_1LC0LD_---1LD_0RE0LB_1RG0RF_1RA1RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_---1RD_0LE0RB_1LG0LF_1LA1LF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LD_0LF0LG_0LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA1RD_0RF0RG_0RC1LC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0RB1RA_---0LF_0RG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_0LB1LA_---0RF_0LG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_03 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LG1RD_---0RE_1RF0LB_1LA1RE_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RG1LD_---0LE_1LF0RB_1RA1LE_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LC1LA_1RB1RE_0RF0LA_0RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RC1RA_1LB1LE_0LF0RA_0LG0LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD0LC_1RA0RA_0LG0LF_0LD---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LD0RC_1LA0LA_0RG0RF_0RD---_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6020_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RG_1LB0LA_1LF0LD_1LG0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LG_1RB0RA_1RF0RD_1RG0LG_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6020_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1LD_1LE0RD_1LF0LE_1RG1RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1RD_1RE0LD_1RF0RE_1LG1LF_1RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_---0LA_1LF0LD_1LB1RG_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_---0RA_1RF0RD_1RB1LG_0RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LC1LD_1RE1RD_0RF0RE_1LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_0RC1RD_1LE1LD_0LF0LE_1RC1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD1LA_1LB0RC_---0LF_1LC1LF_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD1RA_1RB0LC_---0RF_1RC1RF_0LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_11 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE1RB_0RE0LA_0LG1LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE1LB_0LE0RA_0RG1RE_0RE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LA_1LA1RD_1LC1RF_1LB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RA_1RA1LD_1RC1LF_1RB1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RB_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LB_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_14 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD1RC_0LD1RA_1LE0RF_---0RG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD1LC_0RD1LA_1RE0LF_---0LG_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_15 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LD1RG_1RE0LF_---1RF_0LB0LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1RD1LG_1LE0RF_---1LF_0RB0RA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_16 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RG_1RE0LC_1LC1RF_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LG_1LE0RC_1RC1LF_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RD_---1RE_0LA1RA_0RG0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LD_---1LE_0RA1LA_0LG0RF_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA0RF_1LB0LA_0RC0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_19 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LE0RD_1RE1RD_1LA0LG_1LB0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_0RE0LD_1LE1LD_1RA0RG_1RB0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_0LE0LC_1RA0RG_---1RE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_0RE0RC_1LA0LG_---1LE_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_21 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LA0RA_0RC0RA_0RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA0LA_0LC0LA_0LD0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6020_22 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE1LC_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6020_23 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RE_0LE1LA_0RF1RE_1LC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LE_0RE1RA_0LF1LE_1RC1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6020_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RE_1LE---_1LE0LA_1LG0LA_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0LE_1RE---_1RE0RA_1RG0RA_1RA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
