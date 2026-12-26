(* CTL7D_2043.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2043) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LF1LD_0LE0LC_0LB1LF_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RF1RD_0RE0RC_0RB1RF_1LB0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RA1LD_1RE0LG_0RF0RF_0RG1RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LA1RD_1LE0RG_0LF0LF_0LG1LC_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_1RB1RA_0RG0LB_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_1LB1LA_0LG0RB_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LB0LC_1LC0RF_1RG1RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_0RB0RC_1RC0LF_1LG1LA_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RD1LE_1LC1RF_0RA0RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LD1RE_1RC1LF_0LA0LB_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LD_1LE0LE_1RF0LC_0RG0RD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RD_1RE0RE_1LF0RC_0LG0LD_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF0RB_1RE0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF0LB_1LE0RC_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RD_0RG1LE_1RD0LF_1LB1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LD_0LG1RE_1LD0RF_1RB1RG_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2043_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LE_1LF1LC_1LF0RG_1LG1LA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0RE_1RF1RC_1RF0LG_1RG1RA_1LE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_1RG0LE_1LB1LF_0LD0RD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_1LG0RE_1RB1RF_0RD0LD_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_11 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RF_1RE0LA_1LB0LE_0RG0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LF_1LE0RA_1RB0RE_0LG0LA_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LB_1RG1RE_0RG0LF_1LF1LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RB_1LG1LE_0LG0RF_1RF1RC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_0RB0LE_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_0LB0RE_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG1RF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG1LF_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_15 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_0LB1RA_1LB0LF_1LE1RE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_0RB1LA_1RB0RF_1RE1LE_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_16 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LF_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RF_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_17 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LE1LB_1RG1LF_1RF0LB_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RE1RB_1LG1RF_1LF0RB_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LB0LF_1LE0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LG_0RB0RF_1RE0RE_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_19 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RA_1LE0LE_0LF1LD_0RG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LA_1RE0RE_0RF1RD_0LG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RA0LE_1RB0LD_1RG1RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LA0RE_1LB0RD_1LG1LA_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_21 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_1LG0RE_1RF0LD_1LD0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_1RG0LE_1LF0RD_1RD0LA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_22 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1RF0LE_1LB0LB_1LF0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1LF0RE_1RB0RB_1RF0LG_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0RG0LE_1RB0LF_1LE0LE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0LG0RE_1LB0RF_1RE0RE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2043_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1RE0LD_1LF0RC_0LG0LF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1LE0RD_1RF0LC_0RG0RF_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
