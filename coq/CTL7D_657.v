(* CTL7D_657.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 657) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LD_1LB0RG_0LF0RF_1LG1RD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RD_1RB0LG_0RF0LF_1RG1LD_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_01 : ~halts (TM_from_str "1RB---_1LB1RC_0RB0LD_0LA1LE_1RF1LD_0RG1LF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LB0RD_0RA1RE_1LF1RD_0LG1RF_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LB1LA_1RF0RC_1LF1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_1RB1RA_1LF0LC_1RF1RG_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_03 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1LE0RC_1LB1RF_0RG1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1RE0LC_1RB1LF_0LG1LE_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_04 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LF0RF_0RG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RF0LF_0LG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LE1LD_1LA0RF_1RC1LB_1LB1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE1RD_1RA0LF_1LC1RB_1RB1LG_0LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LC0LC_1RF0RC_1RG1RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RC0RC_1LF0LC_1LG1LF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_07 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RG0RE_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LG0LE_0RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1RD_1LG0RE_0LC1RE_1LA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LF1LD_1RG0LE_0RC1LE_1RA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_657_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_0LE1LF_1RF0LC_0RB0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_0RE1RF_1LF0RC_0LB0RG_0LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB1RB_1LC1RD_1LG0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0LB1LB_1RC1LD_1RG0RC_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LG_0RA1RB_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RG_0LA1LB_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RG_1RF0LC_0RA1RD_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LG_1LF0RC_0LA1LD_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1RB_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1LB_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE1LF_0LB0LE_0LG1RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE1RF_0RB0RE_0RG1LG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1RB1RA_1RG1RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1LB1LA_1LG1LD_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE0LA_0RB1LF_1LB1RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1LE0RA_0LB1RF_1RB1LF_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE1LD_1RF1LG_1RA0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_1LE1RD_1LF1RG_1LA0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_18 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE0LA_0LB1LE_1RG1RC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_1RE0RA_0RB1RE_1LG1LC_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_19 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0RD_1RC0RE_1LF0LF_1RC0LE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LG0LD_1LC0LE_1RF0RF_1LC0RE_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_20 : ~halts (TM_from_str "1RB---_1LC1RC_1LE0LD_0LE0LG_1RE0RF_1RA1RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RE0RD_0RE0RG_1LE0LF_1LA1LF_0RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_21 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1RF0RB_1RG1LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1LF0LB_1LG1RE_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_657_22 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0RG_0RF1RA_0RG0LA_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB0LG_0LF1LA_0LG0RA_1LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_23 : ~halts (TM_from_str "1RB---_1LC1RE_1RF1RD_1LA1LE_1LD0LB_1RA0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LF1LD_1RA1RE_1RD0RB_1LA0LG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_657_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1RE0LC_0RG1RB_1RA0RG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_1LE0RC_0LG1LB_1LA0LG_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
