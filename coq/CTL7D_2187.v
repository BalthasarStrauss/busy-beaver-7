(* CTL7D_2187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LA0LD_1LA1RE_0LA0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RA0RD_1RA1LE_0RA0RG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LG_0LE0LD_1LA1LE_0RB1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RG_0RE0RD_1RA1RE_0LB1LB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_02 : ~halts (TM_from_str "1RB1LC_0RC1RA_0RD0RD_1LE1RG_1LF---_0LG0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_0LD0LD_1RE1LG_1RF---_0RG0RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_03 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0RG_0LE1LG_0LA1LF_1LA---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0LG_0RE1RG_0RA1RF_1RA---_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_04 : ~halts (TM_from_str "1RB1LC_0RC1RE_1RD1LF_1RE0RD_1LE0LC_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1LD1RF_1LE0LD_1RE0RC_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_0LE---_1LA1LE_0RD0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_0RE---_1RA1RE_0LD0LG_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_06 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LC_1LE0LA_0RF1RG_1RA1RE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RC_1RE0RA_0LF1LG_1LA1LE_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_07 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LC_1RE0LA_0RF1RG_1RA0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RC_1LE0RA_0LF1LG_1LA0RG_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0RD_1RC0RE_1LF0RF_1LB1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0LD_1LC0LE_1RF0LF_1RB1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_09 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_0LC1RF_1RG0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_0RC1LF_1LG0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RA0LB_0LD1RF_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LA0RB_0RD1LF_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA1LD_1RB0LA_1RG0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA1RD_1LB0RA_1LG0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA1LD_0LF0LA_0RA---_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA1RD_0RF0RA_0LA---_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2187_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LA_0RE0LG_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RA_0LE0RG_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0RE_1LA1RF_0LF1RG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0LE_1RA1LF_0RF1LG_0LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF1RE_1RC1RB_---0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF1LE_1LC1LB_---0LG_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_1RF1RB_---1RG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1LB0LE_1LF1LB_---1LG_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2187_17 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LE_0RF0RC_0LA1LA_1RA1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RE_0LF0LC_0RA1RA_1LA1LE_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_18 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_0RE1LF_1RB0RD_1RE0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RD1RA_0LE1RF_1LB0LD_1LE0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_19 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_1RG1RE_1LE0RF_0LD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_1LG1LE_1RE0LF_0RD1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_20 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG1LA_1LF0RE_1RD1RA_---0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG1RA_1RF0LE_1LD1LA_---0RG_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_21 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_0RA1LA_1LD1RE_---0LG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RF0RD_0LA1RA_1RD1LE_---0RG_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_22 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LB_1LA1LE_1LG0RF_1RC1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD1RB_1RA1RE_1RG0LF_1LC1LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD1LB_0LE0LG_1RF0LC_0RA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD1RB_0RE0RG_1LF0RC_0LA0RF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2187_24 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LA0LC_1RF1RE_1LG0RD_1RB1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RA0RC_1LF1LE_1RG0LD_1LB1LF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
