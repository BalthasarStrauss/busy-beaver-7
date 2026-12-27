(* CTL7D_2732.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2732) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RE_1RE0LF_1LF0RA_1RD0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LE_1LE0RF_1RF0LA_1LD0RG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_01 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LF_1LD0LE_1LF1RA_0RG0LC_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RF_1RD0RE_1RF1LA_0LG0RC_1RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LG_0LA1LD_0RA0LC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RG_0RA1RD_0LA0RC_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LF_0LE0RF_1RC0LD_1LC1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RF_0RE0LF_1LC0RD_1RC1LG_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_04 : ~halts (TM_from_str "1RB---_1LB0LC_1RC1RD_0RE0RA_0RB0LF_1LE0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LC1LD_0LE0LA_0LB0RF_1RE0RG_1LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_05 : ~halts (TM_from_str "1RB---_1LC0LA_1LD0LC_1RE0LE_1LG0RF_1RE0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1RD0RC_1LE0RE_1RG0LF_1LE0LG_0LC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2732_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1RD_0RE0RD_0RC1LC_1LE0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1LD_0LE0LD_0LC1RC_1RE0RG_1RA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0RB_1RE0LB_0RF1RA_1LF1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0LB_1LE0RB_0LF1LA_1RF1LG_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RG1LA_0LF0LE_1LD0RC_1LB1LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LG1RA_0RF0RE_1RD0LC_1RB1RD_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_09 : ~halts (TM_from_str "1RB---_1LC0LG_0LC0LD_1RE0LG_0RF0RA_1RB0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RC0RD_1LE0RG_0LF0LA_1LB0LB_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_10 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1RD0RE_1LF0LB_1LE1RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LF0RD_1LD0LE_1RF0RB_1RE1LA_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LC1LA_0RF0RC_0RG1LC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RC1RA_0LF0LC_0LG1RC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0RB_1LF0RG_1RG0LB_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE0RD_1RC0LB_1RF0LG_1LG0RB_0LE1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1RB0LF_1RA0LE_1LG1LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RE1RD_1LB0RF_1LA0RE_1RG1RD_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1LB0LD_1LG1RF_0RG0LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE1RD_1RB0RD_1RG1LF_0LG0RB_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_15 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LD_1LC1RF_0LF0RB_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RD_1RC1LF_0RF0LB_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_16 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_17 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_0RG0RF_0RA1LE_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_0LG0LF_0LA1RE_0RC1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_18 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1LE1LG_1RF0LB_0LG1RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1RE1RG_1LF0RB_0RG1LF_0RB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LE_0LA0LC_0RG0RB_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1RE_0RA0RC_0LG0LB_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_20 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LG_0RA0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RG_0LA0RF_0RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_21 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA1RC_0RG0RD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RG_1LA1LC_0LG0LD_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE0RG_1RA0LC_0RD1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_0RE0LG_1LA0RC_0LD1LG_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_23 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0RG_0LF0RB_1RG0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0LG_0RF0LB_1LG0RC_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2732_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RB0LC_1RF0LF_0LF1RA_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0LB0RC_1LF0RF_0RF1LA_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
