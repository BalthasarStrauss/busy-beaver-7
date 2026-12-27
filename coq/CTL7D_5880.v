(* CTL7D_5880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_00 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1LE0RD_1LG1LF_1RF1LC_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA1LD_1RE0LD_1RG1RF_1LF1RC_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1RD_1LC0RB_0LF0LA_1LD0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RE1LD_1RC0LB_0RF0RA_1RD0RG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RE1LA_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LE1RA_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RD_0RB1LE_1LF1LA_1RB0LB_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LD_0LB1RE_1RF1RA_1LB0RB_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_04 : ~halts (TM_from_str "1RB---_0LC1LD_1RF0LD_0RE1LB_1RC1RG_1RG1RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LF0RD_0LE1RB_1LC1LG_1LG1LE_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_05 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0RD_0RE1LG_1LB1RE_1LD0LD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LD0LD_0LE1RG_1RB1LE_1RD0RD_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_06 : ~halts (TM_from_str "1RB---_0LC1LG_1LA0RD_1LE0LB_0RF1RF_1LB1RE_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RA0LD_1RE0RB_0LF1LF_1RB1LE_0LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5880_07 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0RA_0LE0LG_1LD1RF_1RE0LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0LA_0RE0RG_1RD1LF_1LE0RF_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_08 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_0LE0LA_1LB0LF_1LG0RA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LC_0RE0RA_1RB0RF_1RG0LA_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_09 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LE_0RE1RD_1LF0LE_1LC0LB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RE_0LE1LD_1RF0RE_1RC0RB_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RD_1LE0RE_0RD1LF_0RF1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LD_1RE0LE_0LD1RF_0LF1LG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD1RA_1LE0RF_---0RG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD1LA_1RE0LF_---0LG_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD1RA_1LF1RC_0LG0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD1LA_1RF1LC_0RG0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LC0LG_1LF0RB_0LF1RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RC0RG_1RF0LB_0RF1LE_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RG_0LD1RA_1LF0RB_1LE1LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LG_0RD1LA_1RF0LB_1RE1RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LG_1LE0LC_0RB0LD_1RG0LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RG_1RE0RC_0LB0RD_1LG0RA_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LD0LE_0LF1RA_1LA0RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RD0RE_0RF1LA_1RA0LG_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_17 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0LE0LF_0RA0LE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_1RC1LA_0RE0RF_0LA0RE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_18 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LA_1LE0RB_1LG0LF_0LE0RC_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RA_1RE0LB_1RG0RF_0RE0LC_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_19 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LE0LG_0RF0RB_0LA0LB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RB1LC_1RE0RG_0LF0LB_0RA0RB_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_20 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RB_0LD1RA_1LF1RC_1RE0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LB_0RD1LA_1RF1LC_1LE0RG_0RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_21 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RE_0LE1LC_0RA1LD_1RB0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LE_0RE1RC_0LA1RD_1LB0LG_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_22 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LF_0RF0RE_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0RB0RF_0LF0LE_1LG1LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_23 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_0RC1RD_1LF1LD_0LA1LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_0LC1LD_1RF1RD_0RA1RG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5880_24 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0LD_0RE1RF_0RD1RF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0RD_0LE1LF_0LD1LF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
