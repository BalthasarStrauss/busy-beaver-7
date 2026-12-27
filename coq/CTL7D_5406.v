(* CTL7D_5406.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5406) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1LB_0RE1RC_1RF0LD_1RG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0LD1RB_0LE1LC_1LF0RD_1LG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_01 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE0LF_0LA0RC_0LG1LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE0RF_0RA0LC_0RG1RG_1RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_02 : ~halts (TM_from_str "1RB---_0LC1RD_0RG0LD_1RA0LE_1LF1RC_1RB1LE_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LG0RD_1LA0RE_1RF1LC_1LB1RE_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LC_0LE1LF_1LE0RD_0LG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RC_0RE1RF_1RE0LD_0RG1RA_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5406_04 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_0RE1LD_1RF1LC_1RC1RB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RA_0LE1RD_1LF1RC_1LC1LB_1LE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1RD1LE_0LF0LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1LD1RE_0RF0RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1RD1LE_1RB0LD_1RA0LF_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1LD1RE_1LB0RD_1LA0RF_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_07 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RG_1LE1RB_1RF0LD_0RA0LF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LG_1RE1LB_1LF0RD_0LA0RF_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD0LA_0RE1LG_1RF0RA_0RG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD0RA_0LE1RG_1LF0LA_0LG1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_09 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_0RF0RD_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_0LF0LD_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5406_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF0LG_1RD1LA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF0RG_1LD1RA_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0LE1LD_1LA0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0RE1RD_1RA0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_12 : ~halts (TM_from_str "1RB---_1RC0LA_1RD0LF_1LE0RC_1LB1LC_0RB1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1LD0RF_1RE0LC_1RB1RC_0LB1RG_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_13 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RA_1LE0RA_0LG0LF_0LB1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LA_1RE0LA_0RG0RF_0RB1RG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_14 : ~halts (TM_from_str "1RB---_1RC0LF_0LD1RG_1RA0LE_1LC0RF_1RE0RD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD1LG_1LA0RE_1RC0LF_1LE0LD_0RD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RC_0LE0RA_1RA1RF_1LB0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LC_0RE0LA_1LA1LF_1RB0RG_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LE0LD_0LF0LC_1LA1RC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RE0RD_0RF0RC_1RA1LC_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RC0LF_0LE0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LC0RF_0RE0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RC0LF_1LA0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LC0RF_1RA0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_19 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LD_1RE0LC_0RA1RF_0RE0RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RD_1LE0RC_0LA1LF_0LE0LG_1LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_20 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0LE1RE_1RA1LF_1LA0LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_0RE1LE_1LA1RF_1RA0RC_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_21 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_0LG0LE_1RD0RA_1RG0LF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_0RG0RE_1LD0LA_1LG0RF_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5406_22 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA0RD_1RE0RB_1LA1LE_0LC0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA0LD_1LE0LB_1RA1RE_0RC0LG_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5406_23 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1RE0RF_0LF1LE_1RB1LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1LE0LF_0RF1RE_1LB1RD_1RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5406_24 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD1RF_0RB1LE_0RE1LC_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD1LF_0LB1RE_0LE1RC_---1LG_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
