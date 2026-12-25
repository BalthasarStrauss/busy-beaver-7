(* CTL7D_180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_00 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0LC_1RE0LG_1RF0RG_1LD0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0RC_1LE0RG_1LF0LG_1RD0RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_01 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RF_1LB1LE_1LC0LE_1RG1RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LF_1RB1RE_1RC0RE_1LG1LA_1LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RF_1LB0LB_1LF0LA_1RG0RD_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD1LF_1RB0RB_1RF0RA_1LG0LD_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LB1RF_0LB0LD_1RG1RC_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RB1LF_0RB0RD_1LG1LC_0RF0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RE_1RE0LG_0LF1LE_1RB1LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LE_1LE0RG_0RF1RE_1LB1RD_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_180_05 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LE0LG_1LF0LB_0RD0LA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RE0RG_1RF0RB_0LD0RA_1LG1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_06 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LB1LD_0LF0LC_1RA1LB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RB1RD_0RF0RC_1LA1RB_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_180_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1LG_1LB0RB_0RA0LF_0RC1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1RG_1RB0LB_0LA0RF_0LC1RG_1LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_180_08 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RC_0LE1RF_1LF0LB_1LB0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LC_0RE1LF_1RF0RB_1RB0LG_1LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RF_1RE0RB_1LB1LF_1LG0LA_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LF_1LE0LB_1RB1RF_1RG0RA_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LB0RB_0LF0RC_1LD1LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LG_1RB0LB_0RF0LC_1RD1RA_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LA_1LB0RA_1LB1LF_0RG1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RA_1RB0LA_1RB1RF_0LG1RB_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_12 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0LF_1LF0LG_0LB0RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RB0RF_1RF0RG_0RB0LG_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_13 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LB1LF_0LF0RA_0LD1LB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RB1RF_0RF0LA_0RD1RB_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_14 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0LC0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0RC0LG_0LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_15 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RG0RB_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LG0LB_0RG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_180_16 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RF_0LF1RG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LF_0RF1LG_0LB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_17 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1RD_1RF0LE_1LB0LD_1RB0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RC1LD_1LF0RE_1RB0RD_1LB0LG_1LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_18 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LC_0RA0LC_1LB1LF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RC_0LA0RC_1RB1RF_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_19 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LC_0RA0LC_1LB1LF_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RC_0LA0RC_1RB1RF_0RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_20 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LC_1RE1RG_1LB0RD_0LE0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RC_1LE1LG_1RB0LD_0RE0RD_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_21 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LC_1RE1RG_1LB0RD_0LE1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RC_1LE1LG_1RB0LD_0RE1LA_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_22 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_1LD1LE_1LF0LA_1LG0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_1RD1RE_1RF0RA_1RG0LG_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_23 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_1RE1RA_1LB0RD_1LB1LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_1LE1LA_1RB0LD_1RB1RG_0RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_180_24 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RD_1RE0LB_1LB0RE_1LC0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LD_1LE0RB_1RB0LE_1RC0RG_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
