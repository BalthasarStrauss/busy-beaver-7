(* CTL7D_4254.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4254) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_00 : ~halts (TM_from_str "1RB1LA_1LC1LC_---0LD_1RE0LE_0RF1LC_1LG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_---0RD_1LE0RE_0LF1RC_1RG1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_01 : ~halts (TM_from_str "1RB1LA_1LC1LC_1LF1RD_0RC1LE_---0LF_1RG0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_1RF1LD_0LC1RE_---0RF_1LG0RD_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_02 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1RD_0RC1LE_---0LF_1RD0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_1RG1LD_0LC1RE_---0RF_1LD0RD_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_03 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RA1RD_0RB1LE_---0LF_1RD0LD_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1LA1LD_0LB1RE_---0RF_1LD0RD_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG0LD_1LA1LC_0RA1RF_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RG0RD_1RA1RC_0LA1LF_1RG0LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RB1LD_0LE0RC_1RC0LG_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0LB1RD_0RE0LC_1LC0RG_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1LE0LD_1LA0LE_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1RE0RD_1RA0RE_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_07 : ~halts (TM_from_str "1RB1LA_1RC0RC_0LA1RD_0RE0LF_1LC1LG_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0RA1LD_0LE0RF_1RC1RG_0RG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1RA_1LE0LD_0LF1LE_1RA---_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1LA_1RE0RD_0RF1RE_1LA---_1LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RG_---1LE_0LF0RD_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LG_---1RE_0RF0LD_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4254_10 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RB_1LD0RE_1RG1LF_1RE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LB_1RD0LE_1LG1RF_1LE0RA_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4254_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0RE_0RD1LF_0LA0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0LE_0LD1RF_0RA0RA_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_12 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LB_0RE1RG_1LF0LA_0LE0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RB_0LE1LG_1RF0RA_0RE0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_13 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RB1LD_1LC0RA_0RF1RA_---1RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LB1RD_1RC0LA_0LF1LA_---1LG_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4254_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LG_1RE1RA_1LF---_1LC1LA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RG_1LE1LA_1RF---_1RC1RA_1RC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_15 : ~halts (TM_from_str "1RB1LB_1LA1RC_0LD0LC_1RD0RE_1RF0LB_1RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_0RD0RC_1LD0LE_1LF0RB_1LG0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_16 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RE0LD_1LE1LG_1RF1LE_1LA0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_1LE0RD_1RE1RG_1LF1RE_1RA0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_17 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LD0LD_1RE0LA_1RF---_1LA0RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_0RD0RD_1LE0RA_1LF---_1RA0LG_0LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_19 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LB_0LE1RE_1RF1LG_1RD1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RB_0RE1LE_1LF1RG_1LD1LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_20 : ~halts (TM_from_str "1RB1LB_1LC0RF_---0LD_1LE0LD_1RB1LG_1LE1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_---0RD_1RE0RD_1LB1RG_1RE1LF_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_21 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LF0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RF0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_22 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1RG1RE_0RF1RG_---1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1LG1LE_0LF1LG_---1RA_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4254_23 : ~halts (TM_from_str "1RB1LB_1LC1LE_0RE0LD_1LB0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_0LE0RD_1RB0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4254_24 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA0LD_1LC1LA_0LD1RF_1RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA0RD_1RC1RA_0RD1LF_1LG0LE_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
