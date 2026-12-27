(* CTL7D_5378.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5378) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_00 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF0LD_0RE1RD_0LB1RA_---0LE_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF0RD_0LE1LD_0RB1LA_---0RE_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_01 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF0LD_0RE1RD_0LB1RA_---1RB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF0RD_0LE1LD_0RB1LA_---1LB_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RF0LD_0RE1LB_1LB0LD_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0LF0RD_0LE1RB_1RB0RD_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LE0LE_0RF1LD_0RC1RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---1LD_1RE0RE_0LF1RD_0LC1LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_1LE1LC_0RB0LC_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RD_1RE1RC_0LB0RC_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1LC0LE_1LE0LF_1RD1LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_1RC0RE_1RE0RF_1LD1RF_1RB0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1LF1LE_---0LF_1RA1LC_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1RF1RE_---0RF_1LA1RC_0RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RA_0RB0LE_1RB1RF_0LB---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LA_0LB0RE_1LB1LF_0RB---_0LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RE_1LE---_1LF0LC_1LA0LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LE_1RE---_1RF0RC_1RA0RF_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LC_1RE1RA_1LF1LC_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RC_1LE1LA_1RF1RC_0RA0RE_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1LF1LE_---0LF_1RA1LC_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1RF1RE_---0RF_1LA1RC_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1LF1LE_---0LF_1RA1LC_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1RF1RE_---0RF_1LA1RC_0RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5378_12 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RC_0LE0LF_0LA0LF_1LG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD1LC_0RE0RF_0RA0RF_1RG0LE_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LE1RD_1RF0RB_0LD1LE_1RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RE1LD_1LF0LB_0RD1RE_1LG1RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_1LC1LG_1LG0RF_1RG---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_1RC1RG_1RG0LF_1LG---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_15 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_0LC0RA_1RF0RA_1RG---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_0RC0LA_1LF0LA_1LG---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_16 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RG_1RE1RB_1LA1LF_1RB0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD1LG_1LE1LB_1RA1RF_1LB0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5378_17 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD0RE_0LF0RC_1LF1LD_0LA0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD0LE_0RF0LC_1RF1RD_0RA0LF_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5378_18 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LE1RD_0RB0LB_1RC1LF_0LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LA_1RE1LD_0LB0RB_1LC1RF_0RG---_1RC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_19 : ~halts (TM_from_str "1RB1LB_1LC0LC_1RF1RD_0RF1RE_1LE1LA_0LE0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_1LF1LD_0LF1LE_1RE1RA_0RE0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5378_20 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LA0RG_---0LF_1RA1LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LD1LC_1RA0LG_---0RF_1LA1RC_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5378_21 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_0RE1RF_1LA0RD_0RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_0LE1LF_1RA0LD_0LG0LC_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5378_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_0RE1RF_1LA0RD_1RG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_0LE1LF_1RA0LD_1LG0LC_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5378_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_0RF1RE_1RG0RC_1LA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LF_0LF1LE_1LG0LC_1RA0LD_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5378_24 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LB0RA_0RG0LE_1LF1LE_0RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RB0LA_0LG0RE_1RF1RE_0LC0RA_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
