(* CTL7D_3935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3935_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1LG_1LE1LA_1RF1RG_1LD0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0RC_1RD1RG_1RE1RA_1LF1LG_1RD0LE_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_01 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_02 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RE_1LE0LG_1LF0LF_1RG0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LE_1RE0RG_1RF0RF_1LG0RE_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_03 : ~halts (TM_from_str "1RB---_0LC0LF_1RA1RD_1LE0RG_1LB0LD_0RD1LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LA1LD_1RE0LG_1RB0RD_0LD1RC_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0LE1LC_0RA0LE_1RC1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0RE1RC_0LA0RE_1LC1LG_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_05 : ~halts (TM_from_str "1RB---_0LC0RF_1RA1LD_0LE0RC_0RA1LB_1RG0LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LA1RD_0RE0LC_0LA1RB_1LG0RB_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LD_1LE0LC_0LF1LE_1RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RD_1RE0RC_0RF1RE_1LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_07 : ~halts (TM_from_str "1RB---_0LC1LB_0RD1LD_1RE0LG_1RF0RD_1RA1RE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0LD1RD_1LE0RG_1LF0LD_1LA1LE_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_08 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_09 : ~halts (TM_from_str "1RB---_0LC1RB_1RD1LC_0RG1LE_---0LF_1RD0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LD1RC_0LG1RE_---0RF_1LD0RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3935_10 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1LC_0RE0RB_1LF0RA_0LG0LC_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1RC_0LE0LB_1RF0LA_0RG0RC_1LG0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_11 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0LG_1LE0LB_0RF0LB_1RA1RE_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0RG_1RE0RB_0LF0RB_1LA1LE_1LE1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_12 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_1RE0LC_0RF0RD_0RG0LA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_1LE0RC_0LF0LD_0LG0RA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1RE0RA_1RF0LF_0LG1LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_1LE0LA_1LF0RF_0RG1RE_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_15 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0LE0RB_1LC1LE_1LD0LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0RE0LB_1RC1RE_1RD0RA_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_16 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_1LE0LE_1RF1LC_1LG1RD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RG_1RE0RE_1LF1RC_1RG1LD_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_17 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0LE_1RB0LF_1LE0LE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LG_0RE0RE_1LB0RF_1RE0RE_1LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_18 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LD1LE_1RF0LF_1RG0LE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RD1RE_1LF0RF_1LG0RE_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3935_19 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LE0LA_1RE1LF_0LD0LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RE0RA_1LE1RF_0RD0RG_1LB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3935_20 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1RB0LF_1RC0RA_1LD1RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_1LB0RF_1LC0LA_1RD1LG_0RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_21 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RG_0LE0RA_0LF1LC_1LG0RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LG_0RE0LA_0RF1RC_1RG0LC_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_22 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LF_1LE0RA_0RC0LD_1LG1RC_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RF_1RE0LA_0LC0RD_1RG1LC_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_23 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LB_1LF1LC_0RC0RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RB_1RF1RC_0LC0LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3935_24 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LA_0RE1RA_1LE1RF_1LG0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RA_0LE1LA_1RE1LF_1RG0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
