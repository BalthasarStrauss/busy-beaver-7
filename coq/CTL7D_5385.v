(* CTL7D_5385.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5385) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RF1LD_0RE0LE_1RC0LB_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LF1RD_0LE0RE_1LC0RB_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5385_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LB_1RA1RF_---0LD_0RG0RD_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RB_1LA1LF_---0RD_0LG0LD_1LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5385_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LB_1LE0LE_0RB1RE_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD1RB_1RE0RE_0LB1LE_1LG0LA_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_03 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD0LG_---1LA_0LF1LE_0RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD0RG_---1RA_0RF1RE_0LA0RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_04 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RG_0LB0LE_0LF0RA_1RF1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LG_0RB0RE_0RF0LA_1LF1LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5385_05 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD1LC_0RA1LC_0LF1RA_1LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_0RD1RC_0LA1RC_0RF1LA_1RB1RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_06 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE1LC_---0RF_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE1RC_---0LF_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE1RC_---0RF_1RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE1LC_---0LF_1LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_08 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE1RC_---0RF_1RG1RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE1LC_---0LF_1LG1LA_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_09 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1RB_1RE1LC_---0RF_1RG1RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1LB_1LE1RC_---0LF_1LG1LA_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_10 : ~halts (TM_from_str "1RB1RF_0LB0RC_0LD---_1LE1RD_0LF0LD_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_0RD---_1RE1LD_0RF0RD_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_11 : ~halts (TM_from_str "1RB1RF_0LB0RC_0LD---_1LE1RD_0LF0LD_1RG0RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_0RD---_1RE1LD_0RF0RD_1LG0LA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5385_12 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RC1LB_1RA0RE_1LF---_0LG0RC_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LC1RB_1LA0LE_1RF---_0RG0LC_0RB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_13 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF0RD_1LE---_0LB1RC_1RG0RA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF0LD_1RE---_0RB1LC_1LG0LA_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_14 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF0RD_1LE---_0LB1RC_1RG0RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF0LD_1RE---_0RB1LC_1LG0LA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_15 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LC1RD_1RA0LE_1RD0LD_1RG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RC1LD_1LA0RE_1LD0RD_1LG---_0RG0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_16 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0RF_0LE1RG_1LA1RF_1LF0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0LF_0RE1LG_1RA1LF_1RF0RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_17 : ~halts (TM_from_str "1RB1RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---0LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5385_18 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_1LB1LA_---1RA_1RA0RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LD0RC_1RB1RA_---1LA_1LA0LG_1RG1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_19 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LG1LD_1LE---_1RF0LC_0RA0RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RG1RD_1RE---_1LF0RC_0LA0LA_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_20 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RF0LD_1LE0RG_1LB1LE_0RA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LF0RD_1RE0LG_1RB1RE_0LA0LD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_21 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1RD_1RB0LE_0RB1RE_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1LD_1LB0RE_0LB1LE_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_22 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_---0RB_1RB1LC_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_---0LB_1LB1RC_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_1RB0RB_1RF1LC_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_1LB0LB_1LF1RC_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5385_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LD_1LE0LF_1RA0LG_1LB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RD_1RE0RF_1LA0RG_1RB1LF_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
