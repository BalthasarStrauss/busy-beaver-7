(* CTL7D_1768.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_00 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1LF_0RE0LB_1LE1RA_0RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA1RF_0LE0RB_1RE1LA_0LE1LG_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RG_1RG0RE_---1LF_0LA0LB_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LG_1LG0LE_---1RF_0RA0RB_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LC_1RB0LE_1LC0LF_0LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RC_1LB0RE_1RC0RF_0RB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RG_0RF0LE_1LA0LC_---1RA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LG_0LF0RE_1RA0RC_---1LA_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD1RE_0LA0LE_1RA0LF_1LD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD1LE_0RA0RE_1LA0RF_1RD1RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_0LF0LA_0LG0RD_0LC0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1RE_0RF0RA_0RG0LD_0RC0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LD0LG_1RE0LA_1LA0RF_1RA1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RD0RG_1LE0RA_1RA0LF_1LA1LD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1768_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RC_1LF0LE_1LC1LA_0RB0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0LC_1RF0RE_1RC1RA_0LB0RG_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RE_1RF1LE_0LA0LD_1RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LE_1LF1RE_0RA0RD_1LG---_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RB0LB_0RF0LA_0RD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LB0RB_0LF0RA_0LD1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1768_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_1LF0LA_0RB1RB_0LC1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_1RF0RA_0LB1LB_0RC1RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1768_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1RE0LE_1LA1LE_1RB0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1LE0RE_1RA1RE_1LB0LD_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1RA_1LA0LE_0RA0LA_1RG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1LA_1RA0RE_0LA0RA_1LG0RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1RF0LE_1LB0LF_---0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LC_1LF0RE_1RB0RF_---0RB_1RE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LB_1LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RB_1RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LB0LG_---0LE_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RB0RG_---0RE_0LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_16 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0RG_1LE0LB_1LF1LD_0RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0LG_1RE0RB_1RF1RD_0LG0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_17 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RA_1RE0LD_1RF1LG_0LA0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LA_1LE0RD_1LF1RG_0RA0LB_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1LG0RA_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1RG0LA_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0RB_1LE0LE_1RB0LD_0RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0LB_1RE0RE_1LB0RD_0LC0LG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1768_20 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LE0LD_0RA1LA_---1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_0RE0RD_0LA1RA_---1LG_1LB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1768_21 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RF0RD_1LE1RC_1LB0LD_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_0LF0LD_1RE1LC_1RB0RD_1LG0LD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_22 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_0RE1RD_1LF0LB_1LG0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_0LE1LD_1RF0RB_1RG0RE_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_1LA0RC_1LF0LG_---1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RC_1RA0LC_1RF0RG_---1LA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1768_24 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD---_1LE0RF_1LF0LE_0LG1RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD---_1RE0LF_1RF0RE_0RG1LB_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
