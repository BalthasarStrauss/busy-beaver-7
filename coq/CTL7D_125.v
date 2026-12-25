(* CTL7D_125.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 125) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_125_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_0LA1LD_1RB1RF_0RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_0RA1RD_1LB1LF_0LE1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_1LA1LF_0RF1RD_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LE_1RA1RF_0LF1LD_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_02 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD1RC_0LE0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD1LC_0RE0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_03 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE1RB_0RA1LA_1LC1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE1LB_0LA1RA_1RC1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_04 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE1RB_0RD1LA_1LC1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE1LB_0LD1RA_1RC1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_05 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RC_1LE1LG_0LF0LE_0RA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1LC_1RE1RG_0RF0RE_0LA0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_06 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RG_1LE0RF_0LF0LE_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1LG_1RE0LF_0RF0RE_0LA0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LA_1LE0LB_1LF0LD_0LA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RA_1RE0RB_1RF0RD_0RA1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_10 : ~halts (TM_from_str "1RB1LB_0RC1LB_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_11 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_12 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_13 : ~halts (TM_from_str "1RB1LB_0RC1RE_0RD1RF_1RE---_1LF0LC_0RA0LG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LE_0LD1LF_1LE---_1RF0RC_0LA0RG_0RE1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_14 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0LG_0LE0LD_1RF1LC_0RA0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0RG_0RE0RD_1LF1RC_0LA0LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_15 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0LF_0LE0LD_1RB1LC_1LA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0RF_0RE0RD_1LB1RC_1RA---_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_16 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LD1LC_0RF1RE_---0RD_0RB1RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RD1RC_0LF1LE_---0LD_0LB1LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_17 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LF0LD_1RE0RE_0LA0RG_0LG---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RF0RD_1LE0LE_0RA0LG_0RG---_1LD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_18 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LF0LD_1RE0RE_0LA0RG_1LD---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RF0RD_1LE0LE_0RA0LG_1RD---_1LD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_125_19 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RE0LD_1LE0LC_0RA1RF_1RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1LE0RD_1RE0RC_0LA1LF_1LG0LE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_20 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RE1LD_0LC0LG_0RF0RA_1LC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1LE1RD_0RC0RG_0LF0LA_1RC0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0RD_1LA0RB_1RC0LF_1LG---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0LD_1RA0LB_1LC0RF_1RG---_0RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_1LC0LB_0LD1RF_---1RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_1RC0RB_0RD1LF_---1LG_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_23 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LA0LD_0RE0LC_0LF---_1RG0RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RA0RD_0LE0RC_0RF---_1LG0LD_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_125_24 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RE1LD_0LC0LG_0RF0RA_1LC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LE1RD_0RC0RG_0LF0LA_1RC0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
