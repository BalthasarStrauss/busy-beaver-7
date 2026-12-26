(* CTL7D_2040.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2040) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RF_1LF1LE_1LC0LA_0RG1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LF_1RF1RE_1RC0RA_0LG1RG_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_01 : ~halts (TM_from_str "1RB---_0LC0LB_0LD1LC_1RD0RE_0LF1RF_1RA0LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0RD1RC_1LD0LE_0RF1LF_1LA0RG_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2040_02 : ~halts (TM_from_str "1RB---_0LC0LB_1LD1RC_1RF1LE_1LA0LG_0RC1RD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RD1LC_1LF1RE_1RA0RG_0LC1LD_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2040_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RG1RD_1LE0LG_1LF1LD_1LC1LA_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LG1LD_1RE0RG_1RF1RD_1RC1RA_1RF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC0LG_0LB0RF_0RG0LD_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC0RG_0RB0LF_0LG0RD_1RD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_05 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LD_0RG0RF_0LG0RA_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RD_0LG0LF_0RG0LA_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_06 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB1LC_1LF0RD_0RG1RF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB1RC_1RF0LD_0LG1LF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_07 : ~halts (TM_from_str "1RB---_0LC0RG_0RF1LD_1LE0LD_1RF0LC_0RD1RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LF1RD_1RE0RD_1LF0RC_0LD1LG_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2040_08 : ~halts (TM_from_str "1RB---_0LC1LB_1LD0LD_1RE0LF_1LF0RG_1LA0LC_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD0RD_1LE0RF_1RF0LG_1RA0RC_0LE1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_09 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RD_1LE0RB_1LF0RB_1LG0LE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LD_1RE0LB_1RF0LB_1RG0RE_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_10 : ~halts (TM_from_str "1RB---_0LC1RG_1RA1RD_0RE1LE_1LF1RB_1LD1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LA1LD_0LE1RE_1RF1LB_1RD1RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_1LB0RA_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_1RB0LA_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_12 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_1RG0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_1LG0LB_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1LG0LF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1RG0RF_0RA0LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LA_0RE0RB_1LF0LC_0LB1RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RA_0LE0LB_1RF0RC_0RB1LG_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_15 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0LG0RB_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0RG0LB_1LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_16 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_1RF1RA_0LG0RB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_1LF1LA_0RG0LB_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_17 : ~halts (TM_from_str "1RB---_0RC0LF_1LC0LD_1RE0LG_0RF1RB_1LD0RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RC0RD_1LE0RG_0LF1LB_1RD0LB_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_18 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RF_1LE0RE_1RC1LB_0LG0LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LF_1RE0LE_1LC1RB_0RG0RE_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_19 : ~halts (TM_from_str "1RB---_0RC0LG_1LB1RD_1LD1RE_0RF1LC_1RC1RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RB1LD_1RD1LE_0LF1RC_1LC1LA_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2040_20 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RA_0RE0LG_1RF1RF_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LA_0LE0RG_1LF1LF_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_21 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RF_1LE1RD_1RA0LF_0LE0LB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LF_1RE1LD_1LA0RF_0RE0RB_0RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_22 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LD1LE_1RF0LF_0RG0LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RD1RE_1LF0RF_0LG0RE_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2040_23 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_1RE1LC_0LB1LF_1RG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_1LE1RC_0RB1RF_1LG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2040_24 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1LA_1RE1RC_1LF0LG_0LB0LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1RA_1LE1LC_1RF0RG_0RB0RE_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
