(* CTL7D_952.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 952) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_952_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD0LE_1LG0LE_1LA1LF_0RC---_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD0RE_1RG0RE_1RA1RF_0LC---_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0RE0RE_1RA0LE_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_0LE0LE_1LA0RE_1LG1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1RE1RC_---1RF_1RD0RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1LE1LC_---1LF_1LD0LG_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LD_1RE1LE_1LA1RA_---0RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RD_1LE1RE_1RA1LA_---0LG_1RA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_952_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_1RE1LD_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_1LE1RD_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LA_0LE0RA_1RA0LC_0RD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RA_0RE0LA_1LA0RC_0LD0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LA_1RE0LC_1RG0RC_0RD1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RA_1LE0RC_1LG0LC_0LD1LF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LB_1LE0LG_1LA0LA_0RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RB_1RE0RG_1RA0RA_0LA1LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA1LD_1RB0LA_0RG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA1RD_1LB0RA_0LG0RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_0RA1LF_0RD0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_0LA1RF_0LD0LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RF_1RE0LG_0RC1RB_1RE0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1LF_1LE0RG_0LC1LB_1LE0RE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LB_0RG1LE_1RD0RC_1RE---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RB_0LG1RE_1LD0LC_1LE---_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LC_0RE0LD_1LB1RF_---0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RC_0LE0RD_1RB1LF_---0LG_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LA_---0LE_1RB1LA_1RG1RD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RA_---0RE_1LB1RA_1LG1LD_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LD_1LF0LE_0LG0LC_1RF1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RD_1RF0RE_0RG0RC_1LF1LB_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_15 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_1RA1LD_1RB0LA_0RG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_1LA1RD_1LB0RA_0LG0RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_16 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_1RA1LD_1RB0LA_0RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_1LA1RD_1LB0RA_0LG0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_952_17 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RA_1RE1LD_1RF1LA_---0RE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD0LA_1LE1RD_1LF1RA_---0LE_0RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_18 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_0LE1LE_1LF0LD_1LA0LE_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_0RE1RE_1RF0RD_1RA0RE_1LE0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_19 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LA_0RE0RF_---0LF_1RA0LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RA_0LE0LF_---0RF_1LA0RF_1LD1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_20 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA0RA_0LF0LA_0RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA0LA_0RF0RA_0LA---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_21 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA0RA_0RF0LA_---1LA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA0LA_0LF0RA_---1RA_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_952_22 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RA0LD_1RE1LD_1RF1LA_---0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LA0RD_1LE1RD_1LF1RA_---0LE_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_23 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---0RE_1RA0LF_1LF1RC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---0LE_1LA0RF_1RF1LC_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_952_24 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---0RE_1RA1LF_1RF0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---0LE_1LA1RF_1LF0RC_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
