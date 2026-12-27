(* CTL7D_3422.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3422) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LC0RD_1LE0LE_1RF0LD_1RG0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RC0LD_1RE0RE_1LF0RD_1LG0LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LB1LE_1LF0LG_0LC1LE_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_0RB1RE_1RF0RG_0RC1RE_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_02 : ~halts (TM_from_str "1RB---_0LC0RF_1RA1RD_0LE0LG_1RE0RF_1LG1RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LA1LD_0RE0RG_1LE0LF_1RG1LC_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_03 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LC_0RG1LE_---0LF_0RB0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RC_0LG1RE_---0RF_0LB0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0LE0LD_0LF1LE_0RB0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0RE0RD_0RF1RE_0LB0RF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_05 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RA_1LE0LC_1LF0LD_1RG0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LA_1RE0RC_1RF0RD_1LG0RE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RD_1LE1LF_0RF1LD_1RB0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LD_1RE1RF_0LF1RD_1LB0LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LA_0RE0RB_0LF0LC_1RG1LF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RA_0LE0LB_0RF0RC_1LG1RF_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_1LE0RB_1LB0LF_1LE0LC_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RA_1RE0LB_1RB0RF_1RE0RC_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LD1LE_1RF0LF_0RG0LE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RD1RE_1LF0RF_0LG0RE_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_0LE0LA_0LF0RA_0RA1RC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_0RE0RA_0RF0LA_0LA1LC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_11 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1RA_1LE0LC_0LF0LE_1RG0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD1LA_1RE0RC_0RF0RE_1LG0RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_12 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RF_1LD1LA_1RG1LB_0RG0RF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LF_1RD1RA_1LG1RB_0LG0LF_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_13 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1LG_1LE0RA_1LG0LF_0LE1LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1RG_1RE0LA_1RG0RF_0RE1RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_14 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RF_0LE0RG_0RF1LE_1RA0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD1LF_0RE0LG_0LF1RE_1LA0RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_15 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1RD_1RG0RE_1LB0LF_1LE0LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RC1LD_1LG0LE_1RB0RF_1RE0RE_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_16 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0RG_0LF0LD_1LA0RC_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0LG_0RF0RD_1RA0LC_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_17 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_0LE0LF_1RA1LF_1RD0LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_0RE0RF_1LA1RF_1LD0RD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3422_18 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_0RE0LD_0LF1LC_1RA0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_0LE0RD_0RF1RC_1LA0LG_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_19 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE0LD_0RC1LC_0RA1RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LF_1RE0RD_0LC1RC_0LA1LG_0LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_20 : ~halts (TM_from_str "1RB---_1LC0LA_0RE0LD_1LB1LG_0RA0RF_0RC0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LE0RD_1RB1RG_0LA0LF_0LC0LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_21 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0LD_0LC0RB_0LF0RA_1RF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RE0RD_0RC0LB_0RF0LA_1LF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_22 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB1RF_0RG0RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB1LF_0LG0LC_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3422_23 : ~halts (TM_from_str "1RB---_1LC0LD_0LE0LD_1RE0LC_1RF1RA_0RE1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RE0RD_1LE0RC_1LF1LA_0LE1RG_0RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3422_24 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_1RF0RB_1LF0RD_0LG0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_1LF0LB_1RF0LD_0RG0LA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
