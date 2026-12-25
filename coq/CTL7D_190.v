(* CTL7D_190.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 190) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RC0LD_1LB0RE_0RF0RA_1RG1RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LC0RD_1RB0LE_0LF0LA_1LG1LE_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_1LB0RE_1LC1RF_0RD1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_1RB0LE_1RC1LF_0LD1LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0RB_1LE1RC_0LF0LE_1RF0RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD0LB_1RE1LC_0RF0RE_1LF0LG_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_0LB0LG_1RF1RE_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_0RB0RG_1LF1LE_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE0LG_0RB1RA_1RE0RG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE0RG_0LB1LA_1LE0LG_0RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE0LG_0RB1RA_1RE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE0RG_0LB1LA_1LE1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RG1RD_1RA0LE_1LD0LF_1LB0RC_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LG1LD_1LA0RE_1RD0RF_1RB0LC_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_07 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LC0LB_1RF0RD_1RE0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RC0RB_1LF0LD_1LE0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_08 : ~halts (TM_from_str "1RB---_1LC0LC_0RG0LD_1LE0LA_1RF0RB_1LB0RE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LG0RD_1RE0RA_1LF0LB_1RB0LE_0RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_09 : ~halts (TM_from_str "1RB---_1LC0LC_1LD0LB_0LE1LG_1RF0RC_1RG1RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RD0RB_0RE1RG_1LF0LC_1LG1LA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_10 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RG1LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LG1RC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB1RF_0RG1RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB1LF_0LG1LE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_12 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LF0RF_1RG0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RF0LF_1LG0RC_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_13 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_1RG1RE_0RA0RF_0RC0RB_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_1LG1LE_0LA0LF_0LC0LB_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_14 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LB1LB_0LB1LF_0RG1RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RB1RB_0RB1RF_0LG1LF_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_15 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LB1LC_0RB0RF_0RG1RC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RB1RC_0LB0LF_0LG1LC_0LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_16 : ~halts (TM_from_str "1RB---_1LC0LC_1RF0LD_0RE0LG_0LB1RF_1RD0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LF0RD_0LE0RG_0RB1LF_1LD0LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_17 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1LD_1LB0LA_0RG0RF_0LC1RE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LE1RD_1RB0RA_0LG0LF_0RC1LE_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_18 : ~halts (TM_from_str "1RB---_1LC0LD_0RG1LD_0RE0LE_1LF1LE_0LB1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LG1RD_0LE0RE_1RF1RE_0RB1LG_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_19 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LC_1LE1RA_1RG0LF_1LE0LA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0RC_1RE1LA_1LG0RF_1RE0RA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_20 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LB1LC_1RA0RF_1RG0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_1RB1RC_1LA0LF_1LG0LC_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_21 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1RD_0LE1LB_0LF1RG_1RA0RC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LF1LD_0RE1RB_0RF1LG_1LA0LC_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_22 : ~halts (TM_from_str "1RB---_1LC0LE_0LA0LD_1RA0LF_1LB0RF_0RG0LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RA0RD_1LA0RF_1RB0LF_0LG0RB_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_23 : ~halts (TM_from_str "1RB---_1LC0LE_0LF0LD_0RE1LF_1LB0RG_1RA1RE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RF0RD_0LE1RF_1RB0LG_1LA1LE_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_190_24 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1RC_1RE1RF_1LB1LF_0LG0RB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD1LC_1LE1LF_1RB1RF_0RG0LB_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
