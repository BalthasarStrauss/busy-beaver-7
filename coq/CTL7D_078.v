(* CTL7D_078.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 78) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_00 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LD_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_01 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG1RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG1LB_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_02 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_1RG0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_1LG0LG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_03 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---1RF_0LA1LG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---1LF_0RA1RG_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_04 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RA1LD_1RE1LC_0RG0RF_1RA---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LA1RD_1LE1RC_0LG0LF_1LA---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RD1LB_0RE1RC_1RF0LE_1RA---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LD1RB_0LE1LC_1LF0RE_1LA---_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_06 : ~halts (TM_from_str "1RB0LG_0LC0RB_1LE0RD_1LB0RA_1LF0LA_1RC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1RE0LD_1RB0LA_1RF0RA_1LC0RF_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LA1LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LD1LC_1LE1LC_1LA---_1RG1RF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RD1RC_1RE1RC_1RA---_1LG1LF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_078_09 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA1LD_1RF0RB_1LC0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LE1RD_1RA1RD_1LF0LB_1RC0LE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LF1RD_0RE1LA_1LF0RC_0LA1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RF1LD_0LE1RA_1RF0LC_0RA1RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1LD_0RE0LA_1RE1LF_1RB0RF_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_---1RD_0LE0RA_1LE1RF_1LB0LF_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1RD_0RE1LA_1LA0RA_1LD0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_---1LD_0LE1RA_1RA0LA_1RD0RC_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_13 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LC1LD_1RE0LE_---0LF_1LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_1RC1RD_1LE0RE_---0RF_1RG1RF_0LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_14 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RE_1LB0RE_1LF1RC_---0LC_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1LE_1RB0LE_1RF1LC_---0RC_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_15 : ~halts (TM_from_str "1RB0LG_0RC0LB_0LD0RF_1RE1LB_1RC1RE_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0RD0LF_1LE1RB_1LC1LE_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_16 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD1RG_1RE1RC_1LF---_0RC1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0LD1LG_1LE1LC_1RF---_0LC1RC_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_17 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_18 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_19 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA1RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_20 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD1RG_1RE0LB_1RE1LF_---0LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD1LG_1LE0RB_1LE1RF_---0RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_21 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD---_1RE0LB_1RG0RF_0RD1RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD---_1LE0RB_1LG0LF_0LD1LD_0RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RA_1LE0LF_0LE0LF_1LG---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LA_1RE0RF_0RE0RF_1RG---_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RA_1LE0LF_0LE1LC_1LG---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LA_1RE0RF_0RE1RC_1RG---_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_078_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_0LE0LA_1LB0RF_1LD---_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_0RE0RA_1RB0LF_1RD---_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
