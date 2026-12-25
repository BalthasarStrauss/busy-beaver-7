(* CTL7D_019.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 19) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0RD_1LF1LE_0LF1LA_1RB0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC0LD_1RF1RE_0RF1RA_1LB0RD_1LF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE0LC_0RF0LD_1LD1RC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1RE0RC_0LF0RD_1RD1LC_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_019_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RE_1RD1RE_1LF0LF_0LG1LE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LE_1LD1LE_1RF0RF_0RG1RE_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_1LE0LC_1LF0LB_0RB0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_1RE0RC_1RF0RB_0LB0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_1LE0LC_1LF0LB_0RC0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_1RE0RC_1RF0RB_0LC0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0RG_0RB0LF_1LE0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0LG_0LB0RF_1RE0RG_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0RG_0RD0LF_1LE0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0LG_0LD0RF_1RE0RG_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE1RC_0LF0LC_1RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LD_0RE1LC_0RF0RC_1LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE1RD_0LF0LC_1RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LD_0RE1LD_0RF0RC_1LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0LF_1LC1LB_1LG1RA_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_1LE0RF_1RC1RB_1RG1LA_0RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_0LE1RB_1LF1LD_1LA0LD_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_0RE1LB_1RF1RD_1RA0RD_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1LD0LE_0LF1LF_1LG1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1RD0RE_0RF1RF_1RG1RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_12 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RG_1LE0LC_1LF0LB_0RC0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LG_1RE0RC_1RF0RB_0LC0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_13 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0LD_1RE1RG_1RF0LE_1LB1RC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD0RD_1LE1LG_1LF0RE_1RB1LC_1LE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_14 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RA_1RB0LC_0RG0LF_1RE0LE_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LA_1LB0RC_0LG0RF_1LE0RE_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_15 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1LE0LC_1LF0LB_0RC0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1RE0RC_1RF0RB_0LC0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_16 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LA_0RE0LF_0RB1LC_1LE0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RA_0LE0RF_0LB1RC_1RE0RG_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_17 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE0RG_1RF0LC_1RG1RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE0LG_1LF0RC_1LG1LB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_18 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE1LF_1RF0LC_1RG1RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE1RF_1LF0RC_1LG1LB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_19 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE1RA_1RF0LC_1RG0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE1LA_1LF0RC_1LG0RB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_20 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE1RA_1RF0LC_1RG1RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE1LA_1LF0RC_1LG1LB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_21 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF0LB_1LG1LC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF0RB_1RG1RC_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_22 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF1RB_1LG1LC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF1LB_1RG1RC_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_23 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF1RB_1LG1LC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF1LB_1RG1RC_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_019_24 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF1RB_1LG1LC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF1LB_1RG1RC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
