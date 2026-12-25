(* CTL7D_627.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 627) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RD_1LE0LE_1RF0LD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LD_1RE0RE_1LF0RD_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_627_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_0LE0LD_1LF1LD_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_0RE0RD_1RF1RD_1LF0LA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RG_1LE0LE_1RF0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LG_1RE0RE_1LF0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1LE_1RA0LE_1LD0LF_1LE0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1RE_1LA0RE_1RD0RF_1RE0LB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_04 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RA_1RA0LE_1LD0LF_1RF1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LA_1LA0RE_1RD0RF_1LF1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_05 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1RB1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1LB1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_06 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1RG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1LG---_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD1LC_1LC0LE_1LF0RE_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD1RC_1RC0RE_1RF0LE_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_08 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LC0RD_1RA0LE_1LD0LF_0LG1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RA_1RC0LD_1LA0RE_1RD0RF_0RG1RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_09 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0RB_1RE0LF_1LB0LC_1LE1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RA_1LD0LB_1LE0RF_1RB0RC_1RE1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LB0RA_0RE0LB_1LE0LF_0LC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_0RB0LA_0LE0RB_1RE0RF_0RC1RG_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_11 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RG_1LG0LE_1LF---_1LA1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1RA0LG_1RG0RE_1RF---_1RA1RG_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_12 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD0RF_---0LE_1RA0LB_1RG0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1RD0LF_---0RE_1LA0RB_1LG0RA_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_13 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LA0RD_1RA0LE_1LD0LF_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RA0LD_1LA0RE_1RD0RF_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_14 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LA0RD_1RA0LE_1LD0LF_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RA0LD_1LA0RE_1RD0RF_1RG1RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_15 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LA0RE_1LA1LC_1RG0LF_1LE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RA0LE_1RA1RC_1LG0RF_1RE1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_16 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LA1LG_1RA0LE_1LD0LF_1LB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RA1RG_1LA0RE_1RD0RF_1RB1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_17 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LD0LF_1RE1LD_1RF0RF_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_0RD0RF_1LE1RD_1LF0LF_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_18 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB1RF_1RA0LE_1LC0RE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB1LF_1LA0RE_1RC0LE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_627_19 : ~halts (TM_from_str "1RB0RD_1RC1LD_1RD0RG_0LE0LD_1RE1RF_1LB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1LD0LG_0RE0RD_1LE1LF_1RB0LB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_20 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RA_---1RE_1LB0LF_1LG1LA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RA0LA_---1LE_1RB0RF_1RG1RA_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_21 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RA_1LB0LC_1RG0LF_0LE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LA_1RB0RC_1LG0RF_0RE0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_22 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LD0RG_1LA1LE_0LD1LE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_0RD0LG_1RA1RE_0RD1RE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_23 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0RG_1RE1RA_1LB1LA_1LE0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0LG_1LE1LA_1RB1RA_1RE0RF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_627_24 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0LE_1RF0LE_1LA1LC_---0RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0RE_1LF0RE_1RA1RC_---0LG_1LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
