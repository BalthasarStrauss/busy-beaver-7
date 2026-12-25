(* CTL7D_472.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 472) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RC_1LF0LE_1LC0LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LC_1RF0RE_1RC0RG_0RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_0RE1LA_1LF1RD_1LC0LD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_0LE1RA_1RF1LD_1RC0RD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_0RE1LA_1LF1RD_1LC1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_0LE1RA_1RF1LD_1RC1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1RE1LA_1LF0LC_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1LE1RA_1RF0RC_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1RE1LA_1LF0LC_0LC1LC_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1LE1RA_1RF0RC_0RC1RC_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_1LE0RC_1RC0LF_1LA1LC_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_1RE0LC_1LC0RF_1RA1RC_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_472_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_0RD0LE_1LD1LE_1RF---_0RA0RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_0LD0RE_1RD1RE_1LF---_0LA0LB_1RB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_09 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0LA_1RE---_0RA1RF_1LB0RD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0RA_1LE---_0LA1LF_1RB0LD_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_10 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD---_1LE0RB_0LF1LD_0LA0RD_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD---_1RE0LB_0RF1RD_0RA0LD_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_11 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD---_1RE1LF_1LD0RA_0LG0LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD---_1LE1RF_1RD0LA_0RG0RD_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_12 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD0RE_0RE0LF_0LA1RC_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1RD0LE_0LE0RF_0RA1LC_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_13 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0LA_0RE1LC_1LF0RF_1LA---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD0RA_0LE1RC_1RF0LF_1RA---_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_472_14 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD1LC_1LE1RF_1LA0LB_0RD1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD1RC_1RE1LF_1RA0RB_0LD1LD_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_15 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD1LA_1RE1RA_1RF1LG_1LA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_0LD1RA_1LE1LA_1LF1RG_1RA---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_16 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_17 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_18 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_19 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_20 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_21 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE1RB_0RB1LF_0LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE1LB_0LB1RF_0RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_22 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0LA_1LE1RF_1LB1LE_1LA1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1LD0RA_1RE1LF_1RB1RE_1RA1LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_23 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LA_1LE0LA_1LF1RD_1LB1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD0RA_1RE0RA_1RF1LD_1RB1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_472_24 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1LC_1LE0LA_1LF1RD_1LB1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1RC_1RE0RA_1RF1LD_1RB1LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
