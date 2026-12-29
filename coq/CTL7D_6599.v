(* CTL7D_6599.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6599) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LC_1RA1LG_1RE1LF_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RC_1LA1RG_1LE1RF_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LD_1RA1LG_1RE1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RD_1LA1RG_1LE1RF_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LA_1RE0RB_1RF---_1LG0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RA_1LE0LB_1LF---_1RG0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_03 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RD_0LE1RF_1RA0LD_1LA---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LD_0RE1LF_1LA0RD_1RA---_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RD_0LE1RF_1RA0LD_1LA---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LD_0RE1LF_1LA0RD_1RA---_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_05 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0RD_---0LE_1LF1RC_0LB0LE_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0LD_---0RE_1RF1LC_0RB0RE_1LE1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_0RB1RF_1LG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_0LB1LF_1RG1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6599_07 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LA_1RE0RB_1RF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RA_1LE0LB_1LF---_1RG1LF_1RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RE0LD_0LC0RC_1RF1RD_1RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LE0RD_0RC0LC_1LF1LD_1LB0LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_09 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RE_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_10 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0RA_0LE0LA_1LB0LF_1LG---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0LA_0RE0RA_1RB0RF_1RG---_0RD1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_11 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RB0RE_1RF0RA_0LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LB0LE_1LF0LA_0RG1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_12 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RG_0RE1RD_1LF0LF_0LA1RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LG_0LE1LD_1RF0RF_0RA1LB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RF1RD_1LA0LA_1RF0RB_0RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0LF1LD_1RA0RA_1LF0LB_0LG---_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_14 : ~halts (TM_from_str "1RB1LD_0RC1RC_1RD0LE_1LA0LF_1RF0RB_0LG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1LD0RE_1RA0RF_1LF0LB_0RG1RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6599_15 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RF_1RE0LA_0LA0LD_1RG0RB_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LF_1LE0RA_0RA0RD_1LG0LB_1RC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6599_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LC1RD_0LE0RF_0LA1LE_0RC1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RC1LD_0RE0LF_0RA1RE_0LC1LB_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_17 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RG1LD_1RE0LB_1RF1LA_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LG1RD_1LE0RB_1LF1RA_0RD0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RC_0LE0LG_1LF---_1LA0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0LC_0RE0RG_1RF---_1RA0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_19 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1RD_1RE0LF_1RF1RG_1LD1LA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_---1LD_1LE0RF_1LF1LG_1RD1RA_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_20 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1LC_0LF0RE_---0RF_1RC0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD1RC_0RF0LE_---0LF_1LC0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_21 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB---_1LE0LF_1RD0LD_1LD0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RB---_1RE0RF_1LD0RD_1RD0LG_1LF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_22 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD---_0LA0LE_1RG1LF_1LE0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD---_0RA0RE_1LG1RF_1RE0RD_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_23 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_1LA0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6599_24 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LE_1LB0RF_1RB0LA_---0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RE_1RB0LF_1LB0RA_---0RE_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
