(* CTL7D_4525.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4525) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LA0LC_0RE1RG_1LF1LC_0LF0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA0RC_0LE1LG_1RF1RC_0RF0LG_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_1RD1RE_1LC1LB_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_1LD1LE_1RC1RB_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4525_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_1LE0LD_0LG0LF_0LD0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_1RE0RD_0RG0RF_0RD0RD_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_0LD1RE_1LF0LF_0RB1LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_0RD1LE_1RF0RF_0LB1RG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LC_1LE0LG_1LC1LA_0RF0RD_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RC_1RE0RG_1RC1RA_0LF0LD_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_0RB0RD_1LE1LF_0LG1LC_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_0LB0LD_1RE1RF_0RG1RC_0LG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RC1RD_1RE0RD_1RF0RA_1LB0LC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LC1LD_1LE0LD_1LF0LA_1RB0RC_1RB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RD1RE_1LF0LC_0LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LD1LE_1RF0RC_0RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_1LE0RB_0RF0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RC_1RE0LB_0LF0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1LB0RF_1RD0RD_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1RB0LF_1LD0LD_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RB1LD_0LE0LD_0RC1RG_0RF0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB1RD_0RE0RD_0LC1LG_0LF0LA_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4525_11 : ~halts (TM_from_str "1RB---_1RC---_1LD1RG_0LD0LE_0RB1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD1LG_0RD0RE_0LB1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LF_1LB0RG_0RB1LC_0LB1RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RF_1RB0LG_0LB1RC_0RB1LG_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1LD0RE_0RG1LB_0LA0LF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1RD0LE_0LG1RB_0RA0RF_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE0LE_1LC1RB_1LA1LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE0RE_1RC1LB_1RA1RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_15 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LE0RF_1LF0LE_0LG1RC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RE_1RE0LF_1RF0RE_0RG1LC_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_16 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_0RE---_0LF1LA_1RG1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_0LE---_0RF1RA_1LG1RE_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_17 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_1RE0LE_1LA0LF_0LD---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_1LE0RE_1RA0RF_0RD---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_18 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_19 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LF_0LD1LE_0LC---_0LC1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0RF_0RD1RE_0RC---_0RC1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_20 : ~halts (TM_from_str "1RB0LE_1LC0LD_1LA0LD_0LE1LG_1RF---_0RF0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1RA0RD_0RE1RG_1LF---_0LF0LB_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4525_21 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RC1RD_1RE---_0RF0RG_1LG0LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_0LC1LD_1LE---_0LF0LG_1RG0RC_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_22 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LE0LA_1LF0LD_1RG0LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RE0RA_1RF0RD_1LG0RB_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_23 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1RE1LA_0RF1LC_1LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1LE1RA_0LF1RC_1RE1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4525_24 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF0LD_0RE1LD_0RB0LF_1LA---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF0RD_0LE1RD_0LB0RF_1RA---_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
