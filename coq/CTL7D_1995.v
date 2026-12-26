(* CTL7D_1995.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1995) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE1LD_1LC1RA_1RG0LB_1RC0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE1RD_1RC1LA_1LG0RB_1LC0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LD1LC_1RE0RF_0RB0LA_1LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0RD1RC_1LE0LF_0LB0RA_1RG0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_02 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG1RD_1LC1RE_1LA0RE_0LA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG1LD_1RC1LE_1RA0LE_0RA0RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1RB_0RB0RA_1LF---_1LG0LC_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1LB_0LB0LA_1RF---_1RG0RC_0RA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RB0RE_0LE1RB_1LG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LB0LE_0RE1LB_1RG---_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1RC_0LE0RB_1LA0RD_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1LC_0RE0LB_1RA0LD_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_07 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0LC_1RD0RE_1LF1RE_0RG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0RC_1LD0LE_1RF1LE_0LG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_08 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LC_1RD0RE_1LF1RE_1LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RC_1LD0LE_1RF1LE_1RG1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_09 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE1LD_1LB1LC_1RF0LA_0RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_0RE1RD_1RB1RC_1LF0RA_0LG0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_10 : ~halts (TM_from_str "1RB0LF_1LC1LG_---1LD_1RE0LA_1RA0RA_0RD0LB_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_---1RD_1LE0RA_1LA0LA_0LD0RB_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD1RD_0LE0LC_1LA0RB_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD1LD_0RE0RC_1RA0LB_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_12 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1LB_1RE1LA_0RF0RB_1LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1RB_1LE1RA_0LF0LB_1RG0RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_13 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RD_1LB1RG_1RF0LB_0RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LD_1RB1LG_1LF0RB_0LA1LC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1995_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1LD_1RF1LE_0LD0RE_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1RD_1LF1RE_0RD0LE_1RA0RG_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_0RD1LE_1LF1RE_1LA1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_0LD1RE_1RF1LE_1RA1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1995_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RE_1RE1RG_1LA0LE_1RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LE_1LE1LG_1RA0RE_1LA1RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LC_0LE0RA_1LG1LF_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RC_0RE0LA_1RG1RF_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1995_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RF_0RA0LE_0LD0LC_1RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LF_0LA0RE_0RD0RC_1LD0LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LC_1RF1RE_1LC---_0RG1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RC_1LF1LE_1RC---_0LG1LF_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RF_0LE1LD_0RA0LA_0LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LF_0RE1RD_0LA0RA_0RG1RA_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RE_1LE1RG_1LF0RF_0LA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LE_1RE1LG_1RF0LF_0RA1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_23 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LB_1LE1RC_0LA0RA_1LD0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RB_1RE1LC_0RA0LA_1RD0RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1995_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0LA_1RE1RG_1LF0RA_1RD1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0RA_1LE1LG_1RF0LA_1LD1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
