(* CTL7D_1153.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1153) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_00 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LE1LA_1LB0RD_1RF1LE_1RD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1RE1RA_1RB0LD_1LF1RE_1LD1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_1LE0LA_1RF1LD_0LD0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_1RE0RA_1LF1RD_0RD0LD_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_02 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0RF_1RE---_0LF1RA_0LG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD0LF_1LE---_0RF1LA_0RG1RF_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LB1LD_1RE0RD_1LA1RF_1RD---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RB1RD_1LE0LD_1RA1LF_1LD---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LE_1RE1LD_1LF0RB_1LC0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RE_1LE1RD_1RF0LB_1RC0RF_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RA_0LE0LG_1RA0RF_1LC---_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD1LA_0RE0RG_1LA0LF_1RC---_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RA_0LE1LA_0LA0LF_1LA1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LA_0RE1RA_0RA0RF_1RA1RE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_07 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD---_1RE1LF_1LD0RA_0LG0LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD---_1LE1RF_1RD0LA_0RG0RD_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LG_1LE0RG_1RB---_1LA1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1RG_1RE0LG_1LB---_1RA1LA_1RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1153_09 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD1LB_1RE0LF_1RF1RD_1RB0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD1RB_1LE0RF_1LF1LD_1LB0LE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LB1LA_---0LE_1RF0RC_1LG0RF_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RB1RA_---0RE_1LF0LC_1RG0LF_1LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_11 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_1LB0RB_1RA0LA_0RD0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_1RB0LB_1LA0RA_0LD0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_12 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LF0LD_0LE0RB_1RA0LA_0LE0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RF0RD_0RE0LB_1LA0RA_0RE0LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA0RD_0LF0RE_1LD0RC_0LC---_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA0LD_0RF0LE_1RD0LC_0RC---_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1153_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1RB_0RF1LE_0LA0LF_1RB---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1LB_0LF1RE_0RA0RF_1LB---_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_15 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA1LD_0LE0RF_1RF0LE_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RA1RD_0RE0LF_1LF0RE_1LA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_16 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0RD_1RF0RE_0RB---_1LG0RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0LD_1LF0LE_0LB---_1RG0LG_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LB_0RD0LE_1LA---_1RG0LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RB_0LD0RE_1RA---_1LG0RB_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_18 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD1LB_1RD0RE_0LA0RF_1LF0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD1RB_1LD0LE_0RA0LF_1RF0LC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_19 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RE0RF_1RD1LF_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LE0LF_1LD1RF_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_20 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0LD_1LE1LB_1RF0RA_0LB0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_---0RD_1RE1RB_1LF0LA_0RB0LE_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD1LA_---1RE_1RF1LC_1LD0RE_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LD1RA_---1LE_1LF1RC_1RD0LE_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_22 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1RE1LC_0RC1RF_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1LE1RC_0LC1LF_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LA_1LA0RF_1LA1RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LE0RA_1RA0LF_1RA1LE_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1153_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
