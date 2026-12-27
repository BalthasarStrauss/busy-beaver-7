(* CTL7D_4946.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4946) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE1RG_1LC0LF_1RE1LB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_1LE1LG_1RC0RF_1LE1RB_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0LA_1LE0RG_1LB0LF_0LG1RC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0RA_1RE0LG_1RB0RF_0RG1LC_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_02 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_0LA1LE_1RC0LF_1LD0LB_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA1LG_0RA1RE_1LC0RF_1RD0RB_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1RE0RG_1LE1RF_1RA1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1LE0LG_1RE1LF_1LA1RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_0LE0LC_1RA1LA_1LC1RF_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_0RE0RC_1LA1RA_1RC1LF_0LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_05 : ~halts (TM_from_str "1RB---_0RC1LG_0LD1RD_1LE0RA_0RG0LF_0LE0LB_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0RD1LD_1RE0LA_0LG0RF_0RE0RB_1LC1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_06 : ~halts (TM_from_str "1RB---_0RC1LG_0LD1RE_1LE1RB_1RC0LF_1LG0LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0RD1LE_1RE1LB_1LC0RF_1RG0RB_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_07 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1LE_1LE0RG_0RG0LF_1LC0LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1RE_1RE0LG_0LG0RF_1RC0RB_1LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_08 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RA_1LE1LG_1RC0LF_1LG0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LA_1RE1RG_1LC0RF_1RG0RD_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_09 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1LG_0LE0LD_0RF0LC_1RF0RA_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1RG_0RE0RD_0LF0RC_1LF0LA_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_10 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RF_0LE0RF_1LA0LF_1LG1RB_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LF_0RE0LF_1RA0RF_1RG1LB_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LC_0LE0LD_1LF1RA_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RC_0RE0RD_1RF1LA_1LG0RF_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RF0LC_1RF0RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LF0RC_1LF0LA_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_13 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1LD_0LG1RE_0RB0RF_1LG0RD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LA1RD_0RG1LE_0LB0LF_1RG0LD_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_14 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_1RE0LG_0LF1RF_1RE0RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_1LE0RG_0RF1LF_1LE0LA_1LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RD_0RF0LB_1RC0LC_0RG1RF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LD_0LF0RB_1LC0RC_0LG1LF_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_16 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RD0RE_1LB0RG_1LA0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD0RB_1LD0LE_1RB0LG_1RA0RC_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4946_17 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1LE0RA_1LC0LE_1LB1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0RD_1RE0LA_1RC0RE_1RB1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_18 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RC_0RF1LC_1LA0RA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LE0LC_0LF1RC_1RA0LA_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_19 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LG0RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RG0LE_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_20 : ~halts (TM_from_str "1RB---_1LC0RA_1LE1RD_0RG1RC_1LF0LF_1RB0LE_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE1LD_0LG1LC_1RF0RF_1LB0RE_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_21 : ~halts (TM_from_str "1RB---_1LC0RA_1LE1RD_0RG1RC_1LF0LF_1RB0LE_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE1LD_0LG1LC_1RF0RF_1LB0RE_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_22 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LC_1RF0LC_1RG0RE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RC_1LF0RC_1LG0LE_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_23 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RB_1RC0LF_1RF1RA_1LG1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LE1LB_1LC0RF_1LF1LA_1RG1RG_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4946_24 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LG_1LF0LC_1LA0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RG_1RF0RC_1RA0RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
