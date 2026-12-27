(* CTL7D_4497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LD0LC_1LA1RE_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RD0RC_1RA1LE_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_01 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RF_1LE1LG_0LE1RF_1LB0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LF_1RE1RG_0RE1LF_1RB0RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD0LE_1LF0LC_0LA1LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD0RE_1RF0RC_0RA1RE_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_03 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_0LD1LE_0LA0LE_1LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_0RD1RE_0RA0RE_1RG0LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LE_0LE1LG_1LE0LF_0LA1LF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RE_0RE1RG_1RE0RF_0RA1RF_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LF1RG_0RF1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RF1LG_0LF1RA_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4497_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0RD_1LE0LD_1LA1RF_0RF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG0LD_1RE0RD_1RA1LF_0LF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4497_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_1LA0RB_1LF0RC_1RD0LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_1RA0LB_1RF0LC_1LD0RG_1RE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LA_0RD1RE_1LE0LC_0RE0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RA_0LD1LE_1RE0RC_0LE0RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_09 : ~halts (TM_from_str "1RB---_1LC1LE_0LC1LD_1LA0LD_0LF0LE_1RG0RB_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC1RD_1RA0RD_0RF0RE_1LG0LB_0LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_10 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0RB_1RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LC_1RE0LB_1LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LF1RD_1RA0RE_1LC0LD_0RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RF1LD_1LA0LE_1RC0RD_0LA0RG_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LG1LE_0LA0LE_0RF0LG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RG1RE_0RA0RE_0LF0RG_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LF_1LB0RG_0RB1LC_0LB1RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RF_1RB0LG_0LB1RC_0RB1LF_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE0LD_1LB1RA_1LD0LG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1LE0RD_1RB1LA_1RD0RG_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_15 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE1LE_0LA1RB_1RA1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE1RE_0RA1LB_1LA1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA1LC_0RE0RF_1LG0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RA1RC_0LE0LF_1RG0RD_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4497_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RG0RE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LG0LE_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_18 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_0LE0RG_1LE0LF_0LA0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LC_0RE0LG_1RE0RF_0RA0RB_1RF0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_19 : ~halts (TM_from_str "1RB0LA_1LB1LC_1RD0LF_1LA1RE_1LE0RD_---0LG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1RC_1LD0RF_1RA1LE_1RE0LD_---0RG_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_20 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0LD_0RE1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0RD_0LE1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_21 : ~halts (TM_from_str "1RB0LA_1LC0LF_---1RD_0RD1RE_1LF0LC_0LA0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_---1LD_0LD1LE_1RF0RC_0RA0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_22 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LE0LD_1RD0RB_---1LA_0RG1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RE0RD_1LD0LB_---1RA_0LG1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RF0LD_1RE---_0RE0RB_0LC1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LF0RD_1LE---_0LE0LB_0RC1RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4497_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LD0LD_1RE---_0RF0LG_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RD0RD_1LE---_0LF0RG_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
