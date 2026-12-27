(* CTL7D_5049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5049) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5049_00 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0RC_0RA0LF_0LE1LD_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0LC_0LA0RF_0RE1RD_0RB1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RG_1LA1LB_0LF0LF_---0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD1LG_1RA1RB_0RF0RF_---0LG_1RD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_02 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RG_1LA1LB_0RD0LF_---0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD1LG_1RA1RB_0LD0RF_---0LG_1RD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RF0LE_1RD1LD_0RG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LF0RE_1LD1RD_0LG1RA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_04 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_0LA0RF_0LC---_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_0RA0LF_0RC---_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1RF0LE_1RD1LD_---1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1LF0RE_1LD1RD_---1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA1LE_1RA0RF_1LD0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA1RE_1LA0LF_1RD0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_07 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RA_1RE0LE_0RG1LF_0LA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LA_1LE0RE_0LG1RF_0RA0LD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_08 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD1RG_1LA1LD_1RD1RF_---0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD1LG_1RA1RD_1LD1LF_---0LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RA_---0LE_1RG0LF_1LE1LC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LA_---0RE_1LG0RF_1RE1RC_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_10 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1LE0LD_0LF0LE_1RF0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1RE0RD_0RF0RE_1LF0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_11 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RA_0LE0LG_0RG0LF_1LC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0LA_0RE0RG_0LG0RF_1RC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_12 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1RC_1LE0RD_1LF1LA_0LE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD1LC_1RE0LD_1RF1RA_0RE0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_13 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RD0LC_1LE1RA_---1LF_0LG0LE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1LD0RC_1RE1LA_---1RF_0RG0RE_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5049_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_1LB1LG_1LA1LE_0RA1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE1RD_1RB1RG_1RA1RE_0LA1LA_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5049_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_1LB1LG_1LA1LE_0RA1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE1RD_1RB1RG_1RA1RE_0LA1LA_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5049_16 : ~halts (TM_from_str "1RB0LB_1LC1LC_0LA0LD_1RE0LG_0RF---_0RG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RC_0RA0RD_1LE0RG_0LF---_0LG1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_17 : ~halts (TM_from_str "1RB0LB_1LC1RB_0RF0LD_1RE1LD_1LA0RG_---0RE_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_0LF0RD_1LE1RD_1RA0LG_---0LE_1LF1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LD_1RA0LF_0RF---_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RD_1LA0RF_0LF---_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0RD_1LA1LD_0RG0RC_0LD0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0LD_1RA1RD_0LG0LC_0RD0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_20 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF0LD_0LE0LC_1RE1LB_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF0RD_0RE0RC_1LE1RB_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_21 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LD_0LE0LG_0RA1LE_0RB0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RD_0RE0RG_0LA1RE_0LB0LD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_22 : ~halts (TM_from_str "1RB0LB_1RC0LB_0RD---_1RE1LE_0LF0RG_1LA1RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RB_0LD---_1LE1RE_0RF0LG_1RA1LF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5049_23 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD0RG_1LE0RC_1RF0LE_1LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1LD0LG_1RE0LC_1LF0RE_1RA0RD_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5049_24 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD0RA_0RE1RF_1LE0LA_1RE0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD0LA_0LE1LF_1RE0RA_1LE0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
