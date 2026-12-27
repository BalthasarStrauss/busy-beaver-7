(* CTL7D_3977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_00 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1LC_0LE0LD_1LF1RA_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1RC_0RE0RD_1RF1LA_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_01 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD0RF_1LE1RG_1LF0LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD0LF_1RE1LG_1RF0RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_02 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LC0LB_1RA1LB_1RF1RG_1RA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RC0RB_1LA1RB_1LF1LG_1LA0LC_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3977_03 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RA_0RA0LA_1RF0RG_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LA_0LA0RA_1LF0LG_1LC0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_04 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RB_0LF0LE_1LC0LE_1LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LB_0RF0RE_1RC0RE_1RB1RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_05 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD1RA_1LA0LD_1LF0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LE_1RD1LA_1RA0RD_1RF0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RF0LD_0LE1LD_1RC1LE_1RG0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LF0RD_0RE1RD_1LC1RE_1LG0RE_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_07 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LC1RA_1RA0LG_1LC0RD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1RC1LA_1LA0RG_1RC0LD_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1RC0RF_1LD1LC_0RA0LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1LC0LF_1RD1RC_0LA0RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RG1LD_1LE---_0RF0LB_0LB1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LG1RD_1RE---_0LF0RB_0RB1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3977_10 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RD0LD_1LE1LD_1RB0LA_0RC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_1LD0RD_1RE1RD_1LB0RA_0LC0LG_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_11 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD1RC_1RE---_1LF0RG_1LB0LE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1LD1LC_1LE---_1RF0LG_1RB0RE_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_12 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RG_1LE1LB_1LF1LD_1RA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD1LG_1RE1RB_1RF1RD_1LA1LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LE0LC_0RA1LD_---0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RE0RC_0LA1RD_---0LG_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_15 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RC_0LE0LC_1LG1LF_0RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LC_0RE0RC_1RG1RF_0LG---_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_16 : ~halts (TM_from_str "1RB1RF_1LC---_0LA0LD_0RE1RG_1RA0LG_1LF0RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RA0RD_0LE1LG_1LA0RG_1RF0LC_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_17 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_0RB1LG_1RF0LG_0RA1RC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_0LB1RG_1LF0RG_0LA1LC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_18 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_0LD1LE_0RA1LC_1LE0LG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_0RD1RE_0LA1RC_1RE0RG_0RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_19 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_1LC0LC_0RG1LF_0RD1LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE0RD_1RC0RC_0LG1RF_0LD1RE_1RB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3977_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE0LC_0LF0LG_1LB0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE0RC_0RF0RG_1RB0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1RD_1RF1LE_0LF1LD_1RC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB1LD_1LF1RE_0RF1RD_1LC0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_22 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0LD_1RA0LE_0RA0LA_0LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD0RD_1LA0RE_0LA0RA_0RE1LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LB_1LC1LE_1LB1LF_1RG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LD0RB_1RC1RE_1RB1RF_1LG0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3977_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_0LE1LD_0RF1LD_1RA1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---0RD_0RE1RD_0LF1RD_1LA1LG_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
