(* CTL7D_300.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 300) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LA1LE_0LB1LB_0RG1RF_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_1RA1RE_0RB1RB_0LG1LF_0RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_01 : ~halts (TM_from_str "1RB---_1LC1LE_0LF0LD_1LA0LD_1RA0LC_1RF0RG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RF0RD_1RA0RD_1LA0RC_1LF0LG_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_02 : ~halts (TM_from_str "1RB---_1LC1LF_0RE1LD_0LB0LA_1LG0RF_1LB1RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LE1RD_0RB0RA_1RG0LF_1RB1LE_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LD_1RE1LG_1LF0RG_0LC1LF_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RD_1LE1RG_1RF0LG_0RC1RF_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_04 : ~halts (TM_from_str "1RB---_1LC1LG_1LB1LD_1RE0LG_1RA0RF_1RD1RF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RB1RD_1LE0RG_1LA0LF_1LD1LF_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_05 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LB_1RE0RD_0RG1RF_1RE0RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RB_1LE0LD_0LG1LF_1LE0LE_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LB_0RE1RF_1RA1RD_1RB0RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD1RB_0LE1LF_1LA1LD_1LB0LE_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_07 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LB_0RF0RE_0LF0LC_1RA1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD1RB_0LF0LE_0RF0RC_1LA1LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RG1LD_1LE0LC_0LF1LA_0LG0LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LG1RD_1RE0RC_0RF1RA_0RG0RE_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LA0LD_1RE1RF_1LF0LG_0RB1LE_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RA0RD_1LE1LF_1RF0RG_0LB1RE_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_10 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LB1LD_0RF0RG_0RA1RE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1RB1RD_0LF0LG_0LA1LE_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_11 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LG_1LC0RF_1RE0RC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RG_1RC0LF_1LE0LC_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_12 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE0LF_1RA1RB_1LD1LD_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LG0RD_0RE0RF_1LA1LB_1RD1RD_0LE0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_13 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LA0LG_1RA0RF_1RC0RD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RA0RG_1LA0LF_1LC0LD_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_14 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LF_1RF1RG_1RE0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RF_1LF1LG_1LE0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_300_15 : ~halts (TM_from_str "1RB---_1LC1RD_0LG0RB_1RE0RF_1RF1LC_1LG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG0LB_1LE0LF_1LF1RC_1RG1LA_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1RB_1LE0RD_1RG0LF_0LE0LB_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1LB_1RE0LD_1LG0RF_0RE0RB_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_17 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_0RE0RF_1LF1LA_1LG0LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_0LE0LF_1RF1RA_1RG0RB_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_18 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1RC_1LE1RG_1RB0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LD1LC_1RE1LG_1LB0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_19 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LB1LC_0RA0RF_1RG0RC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RB1RC_0LA0LF_1LG0LC_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_20 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_0LE0LC_0RB0RG_0LG0RB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_0RE0RC_0LB0LG_0RG0LB_1LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_21 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_0LE0LG_0RB0RF_1RA0RB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_0RE0RG_0LB0LF_1LA0LB_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_22 : ~halts (TM_from_str "1RB---_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RG1RB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LG1LB_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_23 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RA0LC_1LB0RF_1RG1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LA0RC_1RB0LF_1LG1LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_300_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_1RB0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_1LB0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
