(* CTL7D_4546.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4546) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1RD_1RE1RD_1LF1LE_1LG1LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1LD_1LE1LD_1RF1RE_1RG1RB_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LC_0LE0RB_1RA1LG_1RE1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RC_0RE0LB_1LA1RG_1LE1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_03 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0LG_1RE0RB_0LA---_0LA1LF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0RG_1LE0LB_0RA---_0RA1RF_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD---_0RE1RA_0LE1LA_0LA0LB_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD---_0LE1LA_0RE1RA_0RA0RB_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE1RA_0LE0LA_0RG0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE1LA_0RE0RA_0LG0RD_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_06 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RE1RD_1RF1RC_1LA1RD_0LD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0LE1LD_1LF1LC_1RA1LD_0RD1RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RF_1RF0LA_0RB0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_0RE0LF_1LF0RA_0LB0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_08 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1RA1LD_1LG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1LA1RD_1RG---_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA1LE_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA1RE_0LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_10 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_0LF1LE_1RA---_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_0RF1RE_1LA---_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_11 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0LC_1RE---_0RE1RF_1LG0RE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0RC_1LE---_0LE1LF_1RG0LE_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_12 : ~halts (TM_from_str "1RB0RD_0RC0RC_1LD0LF_1LE0LD_0LF0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LC_1RD0RF_1RE0RD_0RF0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_13 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF1RB_0RB0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF1LB_0LB0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD0RC_1LE1RD_1RF1LF_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD0LC_1RE1LD_1LF1RF_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_15 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LC1LD_1LE0LD_0LF---_1RG0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RC1RD_1RE0RD_0RF---_1LG0RE_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4546_16 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LA0LD_1LE---_1RE1LF_1RA0LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1RA0RD_1RE---_1LE1RF_1LA0RC_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_17 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RB0LD_1RC0LB_1RF1RC_1RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LB0RD_1LC0RB_1LF1LC_1LG---_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LD_1RE0RD_1LF1LA_---0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0RD_1LE0LD_1RF1RA_---0RE_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_19 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LF0RD_1RE1LD_---1RC_1RB0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RF0LD_1LE1RD_---1LC_1LB0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_20 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD0LA_1LA0LE_1RG0LF_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD0RA_1RA0RE_1LG0RF_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_21 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LG1LD_1LE---_1RF1LD_0RA0LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RG1RD_1RE---_1LF1RD_0LA0RG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4546_22 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD---_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD---_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_23 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RC1LA_1LF0RE_1RG1LF_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_1LC1RA_1RF0LE_1LG1RF_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4546_24 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LG_0RB0LE_1RC0LF_1RA1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD1RG_0LB0RE_1LC0RF_1LA1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
