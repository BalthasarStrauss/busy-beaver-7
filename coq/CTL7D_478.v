(* CTL7D_478.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 478) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LG_1RF1LB_0LF0LB_1RA1RC_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RG_1LF1RB_0RF0RB_1LA1LC_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LC0RD_1RC1RE_1LF0RF_1LB0LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RC0LD_1LC1LE_1RF0LF_1RB0RG_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1LB1RE_0LG1RD_0RA0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1RB1LE_0RG1LD_0LA0RD_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1RE1RD_1LF0RA_1LC0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1LE1LD_1RF0LA_1RC0RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1RF0LE_0RC0LD_0LG1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1LF0RE_0LC0RD_0RG1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_05 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LF_1RE0RD_1LF0RA_1RD0LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1RF_1LE0LD_1RF0LA_1LD0RB_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_06 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RG_1LE0LD_1LF1RG_0RG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD0LG_1RE0RD_1RF1LG_0LG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LD_0LE1LD_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RD_0RE1RD_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LE0LD_0LF1LE_1RA0LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1RE0RD_0RF1RE_1LA0RG_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RE_0LE1LD_1RA1LF_0RG0LF_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LE_0RE1RD_1LA1RF_0LG0RF_0RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RG1RE_0LG1LF_1LC0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LG1LE_0RG1RF_1RC0RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_11 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0RE0LB_1RF1RA_1LC0LC_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0LE0RB_1LF1LA_1RC0RC_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_12 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1LE0RC_1LC0LE_0LG0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1RE0LC_1RC0RE_0RG0RE_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_13 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RF_1RE1LB_1RA0LE_0RA0RG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LF_1LE1RB_1LA0RE_0LA0LG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_14 : ~halts (TM_from_str "1RB---_1RC1LF_1LC1RD_1LB1RE_0RF0RG_1LB0LB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RC1LD_1RB1LE_0LF0LG_1RB0RB_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_478_15 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RA_1RA1LE_0LG0LF_1RE0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LA_1LA1RE_0RG0RF_1LE0RG_1RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_16 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_17 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_18 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LC_1LE1RA_1RG0LF_1RE0LE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RC_1RE1LA_1LG0RF_1LE0RE_1RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_19 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RF1LB_1RF0RB_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1RC_1LF1RB_1LF0LB_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_20 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RB_1LE0LG_1LG1LC_1RA1LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LB_1RE0RG_1RG1RC_1LA1RE_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_21 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RF_0LE1LE_1LF1LD_1LA0LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LF_0RE1RE_1RF1RD_1RA0RE_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_23 : ~halts (TM_from_str "1RB0LA_0LC---_1LF1RD_0RE1RE_1RC1RG_1LA1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RF1LD_0LE1LE_1LC1LG_1RA1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_478_24 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA1LD_0RE1LB_---0RC_0RG1RB_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA1RD_0LE1RB_---0LC_0LG1LB_1RC1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
