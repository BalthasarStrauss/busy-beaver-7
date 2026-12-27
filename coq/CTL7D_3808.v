(* CTL7D_3808.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3808) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LB_1RE1LC_1RF1RC_1RB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RB_1LE1RC_1LF1LC_1LB1LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1LE0RG_1LA0RA_0RC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RC_1RE0LG_1RA0LA_0LC1LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3808_02 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_0RA1LE_1LG1LF_0RG1RC_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---0RD_0LA1RE_1RG1RF_0LG1LC_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0RE---_1RF0LA_1RA1LF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RA0RC_0LE---_1LF0RA_1LA1RF_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_05 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_1RE0LE_0RB1LG_---0LA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF0RD_1LE0RE_0LB1RG_---0RA_1RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_07 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_0RE0RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_0LE0LA_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_08 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE1LA_1RA1LC_0LA0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE1RA_1LA1RC_0RA0RC_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1RF1LB_1RD1LC_0RA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1LF1RB_1LD1RC_0LA---_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB0LC_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB0RC_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LE0RD_1LD1LF_1LA0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RE0LD_1RD1RF_1RA0RD_0LF0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_0RB0LE_0LF0RB_1LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_0LB0RE_0RF0LB_1RC0RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_13 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_---0LE_1LF0RE_0LG0LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LA_---0RE_1RF0LE_0RG0RC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LF_1RA0LE_1LB1LE_0RA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RF_1LA0RE_1RB1RE_0LA0RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3808_15 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD0LF_1LE0LE_1RF0LD_1RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD0RF_1RE0RE_1LF0RD_1LC0LA_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3808_16 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD1RA_0LE1RF_1LB0LE_---1LA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_0LD1LA_0RE1LF_1RB0RE_---1RA_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_17 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_0RB1LE_1LC1RF_1LD0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LE_0LB1RE_1RC1LF_1RD0RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3808_18 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LF_1LF1LE_---0LD_0RA0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RF_1RF1RE_---0RD_0LA0RF_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
