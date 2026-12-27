(* CTL7D_4630.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4630) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1RF1RG_1RG0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1LF1LG_1LG0LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LC_0RE1RD_1LF0RG_1LB0LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LD1RC_0LE1LD_1RF0LG_1RB0RB_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_02 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_0RE1RC_1LF1LE_0LG0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_0LE1LC_1RF1RE_0RG0LB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0LC_1RB0LB_1LF1RF_1RG1RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD0RC_1LB0RB_1RF1LF_1LG1LC_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_04 : ~halts (TM_from_str "1RB---_1LC0LB_1LE1LD_1LA0LF_1RF0RG_1LB1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE1RD_1RA0RF_1LF0LG_1RB1LG_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_0RD1RA_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_0LD1LA_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_0RG0LC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_0LG0RC_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4630_07 : ~halts (TM_from_str "1RB---_1LC0RB_0RD1LA_0RG1LE_1LF0LD_1LD0LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LD1RA_0LG1RE_1RF0RD_1RD0RB_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_08 : ~halts (TM_from_str "1RB---_1LC0RC_1LA0LD_1LE1LD_1LF0RG_1RG1LB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RA0RD_1RE1RD_1RF0LG_1LG1RB_1RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RB1LA_0RG1LE_1LF0LE_1LD0LB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LB1RA_0LG1RE_1RF0RE_1RD0RB_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_0LE1LC_1RF0LF_1RG1RC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_0RE1RC_1LF0RF_1LG1LC_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_11 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LB0RE_1RF1RD_0RA1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LD0RB_1RB0LE_1LF1LD_0LA1LG_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LF_1RE0RB_1RB0LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RF_1LE0LB_1LB0RD_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_15 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LC_1LE1RB_1LF0LE_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RC_1RE1LB_1RF0RE_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_1RG1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_1LG1LE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_17 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_0LC1RE_1RC0LB_0RG1RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_0RC1LE_1LC0RB_0LG1LA_0LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_18 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0RG0LE_0RD1LB_1LG0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0LG0RE_0LD1RB_1RG0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_19 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_20 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RG0LD_1RE0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LG0RD_1LE0RB_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RD0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LD0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LF1LE_1LB0LA_0RB1RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RF1RE_1RB0RA_0LB1LG_0RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LG1LE_1LB0RF_0LA1LF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RG1RE_1RB0LF_0RA1RF_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4630_24 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_0LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_0RC0RG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
