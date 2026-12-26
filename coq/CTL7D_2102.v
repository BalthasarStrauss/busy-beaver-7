(* CTL7D_2102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0RB_1RG1LF_1LC0LF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0LB_1LG1RF_1RC0RF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RC1LE_1LA1LD_1RA1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LC1RE_1RA1RD_1LA1LG_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LC_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RC_1LB0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_1RB0RE_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_1LB0LE_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_04 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0RB_1RA1RB_0RG1RD_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0LB_1LA1LB_0LG1LD_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_05 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE1LB_1RF0LC_0RG0RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE1RB_1LF0RC_0LG0LB_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_06 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_1LC1LC_1LF0LC_1RF0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_1RC1RC_1RF0RC_1LF0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_0LE1RA_0RG0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_0RE1LA_0LG0LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_0LE1LF_1RF1RA_1RE0RB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_0RE1RF_1LF1LA_1LE0LB_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA1RB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA1LB_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0RE0LC_0RC1LB_0RA0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RF1RD_0LE0RC_0LC1RB_0LA0RE_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF0RB_1RE1RB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF0LB_1LE1LB_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LF_1RE0RB_0LC0LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RF_1LE0LB_0RC0RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0RD_0LA1LE_0LF1LE_1RG0LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0LD_0RA1RE_0RF1RE_1LG0RG_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_14 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RE_1RA1LE_0RG0RF_0RD0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LE_1LA1RE_0LG0LF_0LD0RG_0RD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_15 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0LF_1RD1RE_1LB0RA_1RG0LB_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0RF_1LD1LE_1RB0LA_1LG0RB_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_16 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_0LF1LC_0RG0LC_0RF0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_0RF1RC_0LG0RC_0LF0RG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_17 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_18 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LB1LE_1RF0LB_0RA0RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1RB1RE_1LF0RB_0LA0LD_1LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_19 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RC_1LD0RB_1LF0LA_1LG1LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LC_1RD0LB_1RF0RA_1RG1RE_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_20 : ~halts (TM_from_str "1RB---_1RC0LF_0LC1RD_1LE0RE_1RG1LB_0LG0LB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RC1LD_1RE0LE_1LG1RB_0RG0RB_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2102_21 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_0LE0LD_1RE0LF_0LG0RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_0RE0RD_1LE0RF_0RG0LA_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_22 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LD_1LE1RG_1RF1LE_1RA0LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RD_1RE1LG_1LF1RE_1LA0RB_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_23 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1LE_1RF1LC_0LC1RF_1RG0RE_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1RE_1LF1RC_0RC1LF_1LG0LE_0RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2102_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LF_1RG0RE_1RB1LF_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RF_1LG0LE_1LB1RF_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
