(* CTL7D_5429.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5429) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA0RG_0LA0LD_1RB0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LE_1RA0LG_0RA0RD_1LB0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA1RG_0LA0LD_1RB0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LE_1RA1LG_0RA0RD_1LB0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LA0LE_1LF1RD_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RA0RE_1RF1LD_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5429_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0LE_1LA0RB_1RE0LF_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0RE_1RA0LB_1LE0RF_1RG0LA_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LF1LD_1RA0RG_0RB1RE_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RF1RD_1LA0LG_0LB1LE_1LE0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_05 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LG_---1LA_0LF1LE_0RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RG_---1RA_0RF1RE_0LA0RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5429_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD1RG_1LA1LD_1LB1RF_0RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD1LG_1RA1RD_1RB1LF_0LA0RD_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RG_0LB0LE_1LA1LC_1RB1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LG_0RB0RE_1RA1RC_1LB1LE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RG_---1RE_0LB1LA_0LA0RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LG_---1LE_0RB1RA_0RA0LB_1RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LD1RB_0LB0LA_0LF1LD_1LG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0RD1LB_0RB0RA_0RF1RD_1RG---_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5429_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LB_1RA---_0LA0RF_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RB_1LA---_0RA0LF_1LG0RE_0LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_11 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LA1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RA1LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_12 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG0RA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG0LA_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG1LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_14 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RC0LD_0LC1RE_0RA1RE_1LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LC0RD_0RC1LE_0LA1LE_1RG---_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_15 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_1LE0RF_1RC0LA_0LE0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1LG_1RE0LF_1LC0RA_0RE0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_16 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RF_1LE1RG_0RA0LD_0LE1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LF_1RE1LG_0LA0RD_0RE1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LC1RD_1LE0RE_---1RF_0LB1LA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RC1LD_1RE0LE_---1LF_0RB1RA_0RA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5429_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_0LE0LG_1RF0RD_1LA1RE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_0RE0RG_1LF0LD_1RA1LE_0LF0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_19 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RG1RD_1RC1LE_0LG0RF_---1RE_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LG1LD_1LC1RE_0RG0LF_---1LE_1RA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_21 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LA1LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RA1RA_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_22 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RG1RA_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_23 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RD_1LE0RF_0LA0LD_0RC0LA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LD_1RE0LF_0RA0RD_0LC0RA_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5429_24 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
