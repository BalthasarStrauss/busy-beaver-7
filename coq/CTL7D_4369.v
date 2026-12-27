(* CTL7D_4369.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4369) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4369_00 : ~halts (TM_from_str "1RB0LA_0RC0LA_1RD0LC_1LE0RG_1RA0LF_1LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_1LD0RC_1RE0LG_1LA0RF_1RC0RF_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_01 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1RE1LF_1RG1RF_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE1RD_1LE1RF_1LG1LF_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_02 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD1RG_1LE1RB_0LA0LF_1LA---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD1LG_1RE1LB_0RA0RF_1RA---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RF_1LE1RD_0LA0LB_1RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0LF_1RE1LD_0RA0RB_1LG1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA0LF_1LA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA0RF_1RA---_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_05 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RG1RD_1LE1RD_1LC1LF_1LE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LG1LD_1RE1LD_1RC1RF_1RE0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1LE0RF_1LB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1RE0LF_1RB1LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4369_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1LD_1LE1LA_1LC---_1LA1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF1RD_1RE1RA_1RC---_1RA1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LD_1RA0LF_0RF---_1RG0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RD_1LA0RF_0LF---_1LG0RC_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF1LD_1RE1LF_---1LA_1LE0RC_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF1RD_1LE1RF_---1RA_1RE0LC_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_10 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RE_0LA1LD_1RB1LB_0RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LE_0RA1RD_1LB1RB_0LC0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_11 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RE1LD_1LA1LC_---0RF_1RG1RF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_1LE1RD_1RA1RC_---0LF_1LG1LF_1RC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_12 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LD_1LE1LF_1RF1LD_1LA0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RD_1RE1RF_1LF1RD_1RA0LG_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LF_1LE0RG_1LA0RC_1LD---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RF_1RE0LG_1RA0LC_1RD---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RA0LB_0LF1RE_0RD1RC_1LG---_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LA0RB_0RF1LE_0LD1LC_1RG---_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4369_15 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RE_1LE0LB_1RG0LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LE_1RE0RB_1LG0RF_1RA0RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4369_16 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RE_1LE0RC_0RG0LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LE_1RE0LC_0LG0RF_1RA0RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_17 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB1RG_---1LF_0LG1RB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB1LG_---1RF_0RG1LB_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_18 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RG_1LE0LG_0LB1LE_1RB1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LG_1RE0RG_0RB1RE_1LB1LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_19 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LA_1LE1RB_1RF0LA_---1LC_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RA_1RE1LB_1LF0RA_---1RC_1LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4369_20 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD0LC_1RE0LB_0RG0RF_0RD---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RD0RC_1LE0RB_0LG0LF_0LD---_0RD0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_21 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_1LG0RE_1RF1LC_1RD0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_1RG0LE_1LF1RC_1LD0LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LC0LG_1RB0RF_1LB1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RC0RG_1LB0LF_1RB1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG1LA_0RF0LE_---1RF_1LC1RF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG1RA_0LF0RE_---1LF_1RC1LF_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4369_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1LA0LC_0LF0RD_---1LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1RA0RC_0RF0LD_---1RG_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
