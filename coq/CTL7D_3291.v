(* CTL7D_3291.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3291) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3291_00 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RG_1RE0LE_1LF0LD_0RC1LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LG_1LE0RE_1RF0RD_0LC1RD_0LC0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RG1LB_0LF0LB_1RA1RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LG1RB_0RF0RB_1LA1LC_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_02 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_0RD1LB_0LF0LB_1RA1RC_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_0LD1RB_0RF0RB_1LA1LC_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_03 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RD1LB_0LF0LB_1RA0RD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1LD1RB_0RF0RB_1LA0LD_1LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LE1RB_1RG0LF_1RE1LE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RE1LB_1LG0RF_1LE1RE_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_05 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LF_1RE0LB_1LF0RC_1RG0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RF_1LE0RB_1RF0LC_1LG0RE_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_06 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE1LA_1LD0RG_0LB0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_1LE1RA_1RD0LG_0RB0RG_1RF0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RE0LE_1RB0LD_0RG1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LE0RE_1LB0RD_0LG1LA_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_08 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RF_1RA0LE_1LF1LC_0LD0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD0LF_1LA0RE_1RF1RC_0RD0RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_11 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LE_1LF1LC_1LD0LD_1LA1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RE_1RF1RC_1RD0RD_1RA1LG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LF0LE_0RC0LD_1RC1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RF0RE_0LC0RD_1LC1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RC0LE_0LF0LD_0RA1LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LC0RE_0RF0RD_0LA1RE_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE1LD_1RF1RB_1RA0LF_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE1RD_1LF1LB_1LA0RF_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0LB1LE_1LF0LD_0RC1LA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_0RB1RE_1RF0RD_0LC1RA_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RB_1LE0RG_1LF0LE_1LB0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LB_1RE0LG_1RF0RE_1RB0RF_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_17 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RE_1LF1LC_1RG0LC_1LE1LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LE_1RF1RC_1LG0RC_1RE1RA_1LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_18 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RE_1LA0LE_1LF0RB_1LG1LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LE_1RA0RE_1RF0LB_1RG1RE_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_19 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RF_0LE1LE_1LF1LD_1LA0LE_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LF_0RE1RE_1RF1RD_1RA0RE_1RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_21 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RB_1LE0LF_0LF0LG_1RE0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0LB_1RE0RF_0RF0RG_1LE0RG_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RF0LD_0LB0RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LF0RD_0RB0LE_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_23 : ~halts (TM_from_str "1RB0LA_0LC1LE_1RD1LB_1RC0RF_1LA1RD_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RE_1LD1RB_1LC0LF_1RA1LD_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3291_24 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LA1LC_1LE0RE_1RF1RB_1RG---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RA1RC_1RE0LE_1LF1LB_1LG---_1LC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
