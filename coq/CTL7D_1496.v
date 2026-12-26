(* CTL7D_1496.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1496) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RG_1LE0RD_0LG1LF_1LC0LA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LG_1RE0LD_0RG1RF_1RC0RA_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_01 : ~halts (TM_from_str "1RB---_0LC0LA_1LD0LC_1LE0LB_1RF1LG_1RG0RF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1RD0RC_1RE0RB_1LF1RG_1LG0LF_1RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_02 : ~halts (TM_from_str "1RB---_0LC0LB_1LD1LC_1RE1LE_1RG1RF_0RD1RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RD1RC_1LE1RE_1LG1LF_0LD1LE_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_03 : ~halts (TM_from_str "1RB---_0LC0LB_1LF0RD_1RE0LB_0RC0RG_1LD1LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RF0LD_1LE0RB_0LC0LG_1RD1RA_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_04 : ~halts (TM_from_str "1RB---_0LC0LC_1LF1RD_1RE0RF_1RC0RA_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RF1LD_1LE0LF_1LC0LA_1LD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_05 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1RE1LC_0RF1RB_1LC1RE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RD1RB_1LE1RC_0LF1LB_1RC1LE_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RB_1LE0LC_0LF1LE_1RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LB_1RE0RC_0RF1RE_1LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_07 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1496_08 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE0LA_1RF0RE_0LB1LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE0RA_1LF0LE_0RB1RF_1LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1496_09 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE1LB_0LF1LE_1LG0LD_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0LB_1RE1RB_0RF1RE_1RG0RD_1LG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_10 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1LE_1LB1LC_1RF1LC_0RA1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD1RE_1RB1RC_1LF1RC_0LA1RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_0RE0RB_0LF0RF_1LF0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_0LE0LB_0RF0LF_1RF0RG_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_1RE0LC_0RF1LB_0RG0RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_1LE0RC_0LF1RB_0LG0LA_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LE_1LE0RF_1LC0LC_1RG1RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RE_1RE0LF_1RC0RC_1LG1LE_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_15 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RA_1RE0LD_1LB1RG_1RD1LF_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD1LA_1LE0RD_1RB1LG_1LD1RF_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_16 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RE_1LE0RA_1RC0LF_1LE0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LE_1RE0LA_1LC0RF_1RE0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_17 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LE_1LE0RA_1RG1LF_1LB0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RE_1RE0LA_1LG1RF_1RB0RG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_18 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_1LE0RF_1LC1LD_1LA0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_1RE0LF_1RC1RD_1RA0LG_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1496_19 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LE1RB_0LF1LA_1LG0LB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RE1LB_0RF1RA_1RG0RB_1LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_20 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_0RE0RA_1LF0RA_0LG1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD1RG_0LE0LA_1RF0LA_0RG1RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_21 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1LE1LE_0RG1LF_1LE0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LF_1RE1RE_0LG1RF_1RE0RD_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_22 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RF_1LE1RC_1LF0LG_0LB0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_0LD0LF_1RE1LC_1RF0RG_0RB0RE_1LC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_23 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0LE_1LC0RF_1RC1LC_1RG1RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1LD0RE_1RC0LF_1LC1RC_1LG1LA_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1496_24 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LE_1RE0RA_1LF0LB_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RE_1LE0LA_1RF0RB_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
