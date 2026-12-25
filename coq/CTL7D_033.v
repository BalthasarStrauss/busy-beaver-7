(* CTL7D_033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 33) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_00 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD1LA_1RF1RE_1RG0RD_1RB0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD1RA_1LF1LE_1LG0LD_1LB0RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_01 : ~halts (TM_from_str "1RB0LA_1LC1LE_---0LD_1LA0LC_0RG1RF_1RE0LF_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_---0RD_1RA0RC_0LG1LF_1LE0RF_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_02 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RD0LC_1RE1RA_1RF0RB_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_0LD0RC_1LE1LA_1LF0LB_1RA1LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_03 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1RB_0RE1RA_0RF0RB_1LF1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1LB_0LE1LA_0LF0LB_1RF1RG_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RD0LC_1RE---_1RG0RF_1RA1LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LD0RC_1LE---_1LG0LF_1LA1RA_1RA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_033_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0LB_1RB1RF_1RE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0RB_1LB1LF_1LE1LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_033_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0RE_1RB1RF_1RE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0LE_1LB1LF_1LE0LG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_033_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_1LB0RE_1RB1RF_1RE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_1RB0LE_1LB1LF_1LE1LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0LE_0RF1LD_1RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0RE_0LF1RD_1LG---_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1LA0LC_1LF1RA_1RF0RG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_---0RD_1RA0RC_1RF1LA_1LF0LG_1LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_10 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0LD_0RE0RB_1RD---_1LA0LC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RF0RD_0LE0LB_1LD---_1RA0RC_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_11 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0LD_0RE0RB_1RD---_1LA0LC_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RF0RD_0LE0LB_1LD---_1RA0RC_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_12 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RA_0LF0LE_1RE1RF_0LG0RC_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LA_0RF0RE_1LE1LF_0RG0LC_1LE0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RE_1LF0RC_1RD0RG_1LE1LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LE_1RF0LC_1LD0LG_1RE1RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_14 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD1RF_1LE0RG_1LF1RA_0RB1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD1LF_1RE0LG_1RF1LA_0LB1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_15 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD0RG_1LA1RF_1RA1LE_---0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD0LG_1RA1LF_1LA1RE_---0LA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_16 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD0RB_1LE0LA_1LE0LD_1RA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD0LB_1RE0RA_1RE0RD_1LA1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_17 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RB_1LD1LE_0LG1LA_0RC1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1LD0LB_1RD1RE_0RG1RA_0LC1LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_18 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RB_1LD1LE_1LG1LA_0RC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1LD0LB_1RD1RE_1RG1RA_0LC1LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_19 : ~halts (TM_from_str "1RB0LA_1RC0RD_0RD0RF_0RE0RC_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0LD0LF_0LE0LC_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_20 : ~halts (TM_from_str "1RB0LA_1RC0RD_0RD1RG_0RE0RC_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0LD1LG_0LE0LC_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_21 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_22 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_23 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---0RG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---0LG_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_033_24 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD1LF_1LE1LD_1RB1RA_---1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD1RF_1RE1RD_1LB1LA_---1LG_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
