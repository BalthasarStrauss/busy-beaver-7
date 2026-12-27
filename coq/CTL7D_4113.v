(* CTL7D_4113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_00 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1LE0RF_1LF1LE_1RB0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA1LD_1RE0LF_1RF1RE_1LB0RG_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RG0RD_1LE0LG_1LF1RB_0LC0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LG0LD_1RE0RG_1RF1LB_0RC0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4113_02 : ~halts (TM_from_str "1RB---_0LC0RE_1RA1RD_1LB0RA_1LA1RF_1RG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA1LD_1RB0LA_1RA1LF_1LG1RF_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_1LE0LB_1RB0LE_1RD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RC_1RE0RB_1LB0RE_1LD1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_0RE1LF_1LA0RB_0LA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RD_0LE1RF_1RA0LB_0RA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_05 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE0LD_0RF1RE_1RA0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE0RD_0LF1LE_1LA0LG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_06 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE0LD_1LC1RF_0RG1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE0RD_1RC1LF_0LG1LF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_07 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0LD_1LE0LE_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LE0RD_1RE0RE_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_08 : ~halts (TM_from_str "1RB---_0LC1RG_0RE0LD_0LC1LF_1RA1RG_0LE1LF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0LE0RD_0RC1RF_1LA1LG_0RE1RF_1RC0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_09 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_0RF0LG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_0LF0RG_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_10 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB0LF_0LE1RA_0LD0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LE_1RB0RF_0RE1LA_0RD0RG_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_11 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0LG0RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0RG0LB_1LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_0LE0RA_1RG1LF_1LB1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_0RE0LA_1LG1RF_1RB1RE_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_1RE0RA_1LF1LF_1LB0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_1LE0LA_1RF1RF_1RB0RE_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_14 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_1LE1LG_0LA0LB_0RB0LD_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LF_1RE1RG_0RA0RB_0LB0RD_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_15 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RD_1LE0LG_1LA1LF_1LG0LF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LD_1RE0RG_1RA1RF_1RG0RF_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_16 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1LC_0RE1LF_1LA1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD1RC_0LE1RF_1RA1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_17 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LF_1RE0LA_0LB0RG_1LC0LD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RF_1LE0RA_0RB0LG_1RC0RD_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_18 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RG_0LE0RA_0LF1LC_1LG0RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LG_0RE0LA_0RF1RC_1RG0LC_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_19 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RD_1RF0RC_1LG0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LD_1LF0LC_1RG0RF_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_20 : ~halts (TM_from_str "1RB---_0RC1RD_0LD1RE_1LE0LF_1RF0LD_1LD0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0RD1LE_1RE0RF_1LF0RD_1RD0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_21 : ~halts (TM_from_str "1RB---_0RC1RD_1RD1LE_1RE0RB_1LC0LF_0LG0LF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD1RE_1LE0LB_1RC0RF_0RG0RF_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4113_22 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0RE0LD_0LG1LF_1LD0RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0LE0RD_0RG1RF_1RD0LB_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4113_24 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_0RF0LC_1RF0RA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_0LF0RC_1LF0LA_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
