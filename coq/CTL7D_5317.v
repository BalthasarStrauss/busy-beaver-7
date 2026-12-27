(* CTL7D_5317.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_00 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0LF_0LD1LE_1LF0LE_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0RF_0RD1RE_1RF0RE_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_01 : ~halts (TM_from_str "1RB1RC_1LB1LA_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_02 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LC_0LF0RC_1RA0LD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RC_0RF0LC_1LA0RD_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_03 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_0LF0LF_1LB1LC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_0RF0RF_1RB1RC_------") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5317_04 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LB0LF_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_0RB0RF_------") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_05 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_0RF1RA_---1LD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_0LF1LA_---1RD_------") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_06 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_---0RF_0RC0LD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_---0LF_0LC0RD_------") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_07 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RA_1LB1LE_1RF0LB_---0RD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LA_1RB1RE_1LF0RB_---0LD_------") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5317_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LE_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RE_------") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5317_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RD1RF_0RC---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LD1LF_0LC---_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
