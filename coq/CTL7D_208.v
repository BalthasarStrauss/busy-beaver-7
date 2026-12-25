(* CTL7D_208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LF0LC_0RB0RA_1LE1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1RF0RC_0LB0LA_1RE1RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1RF0LC_0RB0RA_0LG1LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1LF0RC_0LB0LA_0RG1RF_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1RF0LC_0RB0RA_1LE1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1LF0RC_0LB0LA_1RE1RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1RF0LC_0RB0RA_1LE1LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1LF0RC_0LB0LA_1RE1RF_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1LG0RE_0LD1RF_1RD0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1RG0LE_0RD1LF_1LD0LA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0RF0LE_1RB0LD_1LE0LE_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0LF0RE_1LB0RD_1RE0RE_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_0LE0RA_1RG1RF_1LB1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_0RE0LA_1LG1LF_1RB1LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_07 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1LE0RA_0LF0LE_1LG0RA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1RE0LA_0RF0RE_1RG0LA_1LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_08 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LG_1RE1RF_0LF0RC_1RA0LB_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1RG_1LE1LF_0RF0LC_1LA0RB_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_09 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RG_1LE0RA_1RF1LF_0LD1RC_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LG_1RE0LA_1LF1RF_0RD1LC_0LC1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_10 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LF_1RE1LG_1LC1RB_0LG1LD_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RF_1LE1RG_1RC1LB_0RG1RD_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_11 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_12 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_13 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LG_0RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_15 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_16 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LF_1LD1LC_1LD0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RF_1RD1RC_1RD0RG_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LC_1RE0LC_1RG0RF_1LD1LE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RC_1LE0RC_1LG0LF_1RD1RE_0RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LC_0LF1LC_1RG0RB_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_0RF0RC_0RF1RC_1LG0LB_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LC_0LF1LC_1RG0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_0RF0RC_0RF1RC_1LG0LB_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LC_0LF1LC_1RG0RB_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_0RF0RC_0RF1RC_1LG0LB_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_21 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_1RE0LD_0LF0RF_0RG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_1LE0RD_0RF0LF_0LG0RC_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_1RE0LD_0LF0RF_0RG0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_1LE0RD_0RF0LF_0LG0RC_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_1RE0LD_0LF0RF_0RG0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_1LE0RD_0RF0LF_0LG0RC_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_1RE0LD_0LF0RF_1RG0LC_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_1LE0RD_0RF0LF_1LG0RC_0RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
