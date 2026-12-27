(* CTL7D_4312.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4312) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4312_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_1LF1RD_1RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_1RF1LD_1LB1RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4312_01 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_0RA1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_0LA1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4312_02 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_0RF1RD_1RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_0LF1LD_1LB0RD_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_03 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_1LE1RC_0RC0LF_1LD1LF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_1RE1LC_0LC0RF_1RD1RF_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LD_1LA0RE_1RA1LF_0LA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0RD_1RA0LE_1LA1RF_0RA1RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_05 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0LG_1LE0RG_---0LF_0LB1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0RG_1RE0LG_---0RF_0RB1RF_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_06 : ~halts (TM_from_str "1RB1LG_1RC1RE_1RD0RA_1LB1RF_1RA0LD_1LF0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1LD0LA_1RB1LF_1LA0RD_1RF0RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_07 : ~halts (TM_from_str "1RB1RA_0LC0LA_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RA_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_08 : ~halts (TM_from_str "1RB1RA_0LC0RE_---1LD_1RA0LE_1LF1RB_1LG0LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_---1RD_1LA0RE_1RF1LB_1RG0RB_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_09 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1LB_0RA1LC_0RF0LD_0RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RD1RB_0LA1RC_0LF0RD_0LG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA0LD_1RE1LG_1LF0LB_---0LC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA0RD_1LE1RG_1RF0RB_---0RC_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1LA_---1LF_0LG0LE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1RA_---1RF_0RG0RE_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1LA_---1LF_0LG0LE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1RA_---1RF_0RG0RE_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_13 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LE_1RA0LC_0LF0RA_0LG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RE_1LA0RC_0RF0LA_0RG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LA_1RE1RG_1RF---_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0RA_1LE1LG_1LF---_1RG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_15 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RF0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_16 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LC_0RF0LE_1LC1LB_1RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RC_0LF0RE_1RC1RB_1LG1LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_17 : ~halts (TM_from_str "1RB1RB_1RC1LB_1LD0RB_---1LE_1RD1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RB_1RD0LB_---1RE_1LD1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_18 : ~halts (TM_from_str "1RB1RC_1LC---_1RA0RD_1RE1LE_0LF0RA_0LC1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LA0LD_1LE1RE_0RF0LA_0RC1RG_1RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4312_19 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE0LC_0LC1LG_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF1RD_1RE0RC_0RC1RG_0LA0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_20 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0LC_1LF1LE_0RA1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0RC_1RF1RE_0LA1RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4312_21 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA0LB_1LE0RC_---0LF_1LG0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA0RB_1RE0LC_---0RF_1RG0RE_1LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4312_22 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD0LB_0LD1RE_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0LD0RB_0RD1LE_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_23 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RF1LD_1LE0LC_1LF1LB_0RA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LF1RD_1RE0RC_1RF1RB_0LA0RG_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4312_24 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF1LD_1LA0LF_1RB1LE_1LG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LF1RD_1RA0RF_1LB1RE_1RG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
