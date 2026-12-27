(* CTL7D_3868.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3868) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE1LD_1LC0LC_0LC1RF_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE1RD_1RC0RC_0RC1LF_1LG0RB_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3868_01 : ~halts (TM_from_str "1RB0RC_1LC0RB_0RF0LD_1LE0LG_1LA0LF_1LD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0LF0RD_1RE0RG_1RA0RF_1RD1LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_02 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RA0LD_1LE1LG_0LF0LC_0RB---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LA0RD_1RE1RG_0RF0RC_0LB---_0RE1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LC0RD_1LG1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RC0LD_1RG1RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3868_04 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LB_1LE1RA_0LF1LG_0LB1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RB_1RE1LA_0RF1RG_0RB1RD_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RF0LD_1LE---_1LC1LB_0RA0LG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LF0RD_1RE---_1RC1RB_0LA0RG_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RG1RD_0RB1LE_---0LF_1RA0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LG1LD_0LB1RE_---0RF_1LA0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3868_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0LE1LF_1RD1LC_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0RE1RF_1LD1RC_1RG1LA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RG1RD_0LB0LE_0LF1LF_1LC1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LG1LD_0RB0RE_0RF1RF_1RC1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_10 : ~halts (TM_from_str "1RB0RC_1LC1RB_0RA1RD_1RF1LE_0LD0LE_1RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_0LA1LD_1LF1RE_0RD0RE_1LG---_1LC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_11 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1LE_1LF1RF_---0RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1RE_1RF1LF_---0LG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_12 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1LA0LB_1LG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1RA0RB_1RG0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB0LD_0LB1LF_0RD---_0RF0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LB0RD_0RB1RF_0LD---_0LF0LG_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_1LE0RD_0LB0LF_1LA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA0RD_1RE0LD_0RB0RF_1RA1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_15 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RA_1LE0LF_0RB0LB_---1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD0LA_1RE0RF_0LB0RB_---1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_16 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD1RE_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD1LE_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_17 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1LB_1RA0LC_1LC0RF_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1RB_1LA0RC_1RC0LF_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_18 : ~halts (TM_from_str "1RB0RC_1RC1RG_0RD1RC_0RE0LF_1LF1RA_0LD0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0LD1LC_0LE0RF_1RF1LA_0RD0RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_19 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1RG_1RF1LE_0LG1LC_---1RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1LG_1LF1RE_0RG1RC_---1LB_0LA0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_20 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF0LG_1LC0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF0RG_1RC0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_21 : ~halts (TM_from_str "1RB0RD_0LB1LC_0RD1LG_1RF0LE_1LD1LE_1RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0LD1RG_1LF0RE_1RD1RE_1LA1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_22 : ~halts (TM_from_str "1RB0RD_0LC---_1LE1RD_1LC1LE_1RF0LD_0RC0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1RE1LD_1RC1RE_1LF0RD_0LC0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_23 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RA1RD_1LE1LG_1RC0LF_0RD0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_1LA1LD_1RE1RG_1LC0RF_0LD0RE_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3868_24 : ~halts (TM_from_str "1RB0RD_0LC0RF_---1LD_1LE1LB_1RB0LA_1RE0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_---1RD_1RE1RB_1LB0RA_1LE0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
