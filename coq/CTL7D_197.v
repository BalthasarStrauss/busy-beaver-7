(* CTL7D_197.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 197) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0LF0RF_0RG1RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0RF0LF_0LG1LA_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RB0LC_1RF0LF_1LG1RA_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0LB0RC_1LF0RF_1RG1LA_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_02 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_0LE0RA_1RE1RF_0LD0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_0RE0LA_1LE1LF_0RD0LG_0LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_03 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_0LE0RA_1RE1RF_0LD0RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_0RE0LA_1LE1LF_0RD0LG_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_04 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1LA0RF_1LG0RC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1RA0LF_1RG0LC_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_05 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RE0LB_1RE1RF_0RA1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LE0RB_1LE1LF_0LA1LG_0LF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_06 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RE0LB_1RE1RF_0RA1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LE0RB_1LE1LF_0LA1LG_1RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_07 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LD_0RE0LF_1LA1RF_1RC1LG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RD_0LE0RF_1RA1LF_1LC1RG_1LG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_08 : ~halts (TM_from_str "1RB---_1LC1LB_0RE1LD_0RB0LD_1RA1RF_0RG1RE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LE1RD_0LB0RD_1LA1LF_0LG1LE_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_09 : ~halts (TM_from_str "1RB---_1LC1LB_0RF0LD_1LE1RA_0RB0LB_1RD1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LF0RD_1RE1LA_0LB0RB_1LD1LG_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_197_10 : ~halts (TM_from_str "1RB---_1LC1LB_1RA1LD_1LE0RF_1RC1RE_1RD0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LA1RD_1RE0LF_1LC1LE_1LD0RG_1RF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_11 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0RE0LC_0LF0RC_1LG1LA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RC_0LE0RC_0RF0LC_1RG1RA_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_12 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB0LB_1RG0RF_0LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RB0RB_1LG0LF_0RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_13 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB0LB_1RG0RF_1RB0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RB0RB_1LG0LF_1LB0LC_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_14 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1RC0LD_1RA1RF_0LB0RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1LC0RD_1LA1LF_0RB0LG_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_15 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1RC0LD_1RA1RF_0RD0RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1LC0RD_1LA1LF_0LD0LG_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RF0LD_1LE0LG_1LA1RB_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF0RD_1RE0RG_1RA1LB_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_17 : ~halts (TM_from_str "1RB---_1LC1LC_0LD1LB_1RE0LC_0RD1RF_0RA1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RD1RB_1LE0RC_0LD1LF_0LA1LG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_18 : ~halts (TM_from_str "1RB---_1LC1LD_0RE1RD_1RA1RE_1LF0RC_0LD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LE1LD_1LA1LE_1RF0LC_0RD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_19 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0RD_1RG0LE_1LB0RF_1LE1RC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0LD_1LG0RE_1RB0LF_1RE1LC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_20 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1RB_0LB1LB_0RG1RF_1LB0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE1LB_0RB1RB_0LG1LF_1RB0RG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_197_21 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LA_1LE0LE_0LB0LG_0RD0RC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LF1RA_1RE0RE_0RB0RG_0LD0LC_0LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_22 : ~halts (TM_from_str "1RB---_1LC1LE_0LC1LD_1LA0LG_1RE1RF_0RF0RB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC1RD_1RA0RG_1LE1LF_0LF0LB_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_23 : ~halts (TM_from_str "1RB---_1LC1LE_0LF0LD_1LA0LE_0LB0RB_1RF0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RF0RD_1RA0RE_0RB0LB_1LF0LG_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_197_24 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_1RF0LB_0LA1LB_0LC0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_1LF0RB_0RA1RB_0RC0LG_1LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
