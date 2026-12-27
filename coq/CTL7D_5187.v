(* CTL7D_5187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_00 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0LA_1LF1LE_---1LC_0LG0RE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0RA_1RF1RE_---1RC_0RG0LE_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_0LA1RE_0LF0RD_0LD1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB0LA_0RA1LE_0RF0LD_0RD1RF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0LA0LE_0LA1LD_0LC1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_0RA0RE_0RA1RD_0RC1LC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_03 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_04 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RD1LC_0RE0RC_1LF---_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_1LD1RC_0LE0LC_1RF---_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_05 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA1RB_1LE0RF_0LB---_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA1LB_1RE0LF_0RB---_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LA0RA_1LE0RF_---0LB_0RG1LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RA0LA_1RE0LF_---0RB_0LG1RG_0RD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_1LD1RE_1LA0RB_0RF0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD0LC_1RD1LE_1RA0LB_0LF0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_08 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_0LE0RC_0LD1RF_1RG---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_0RE0LC_0RD1LF_1LG---_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_09 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LB0LF_0RG1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RB0RF_0LG1LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_10 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LD1RG_1LE---_0LF1LC_1RG1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RD1LG_1RE---_0RF1RC_1LG1RA_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_11 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LF1LA_1RA0RE_0RD0LB_0LE1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RF1RA_1LA0LE_0LD0RB_0RE1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_12 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LD1LB_1LA0LG_1RA0RF_1RE1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RD1RB_1RA0RG_1LA0LF_1LE1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD1LB_0LE0LG_1RF1RB_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD1RB_0RE0RG_1LF1LB_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_14 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1RB0RF_0RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1LB0LF_0LG0RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_15 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RG_1RF0LE_1LA0RD_1RE---_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LG_1LF0RE_1RA0LD_1LE---_0RF0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_16 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RE1LE_1LG1LF_1LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LE1RE_1RG1RF_1RA0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_17 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD1RB_---0RE_1RF1RG_1LD0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LD1LB_---0LE_1LF1LG_1RD0RC_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_18 : ~halts (TM_from_str "1RB1LC_0RC---_0RD0LF_1RE1RF_1LC0RF_1RG0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0LD0RF_1LE1LF_1RC0LF_1LG0RG_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_19 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LA_0RE0LD_1RA---_1RG1RF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RA_0LE0RD_1LA---_1LG1LF_1LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_20 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_1LE1LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_1RE1RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_21 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_1LA0RA_0RG1RF_0RC0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_1RA0LA_0LG1LF_0LC0LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5187_22 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LA1LD_1RE1RB_---1RA_1RE1RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RA1RD_1LE1LB_---1LA_1LE1LG_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5187_23 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD1LE_0LA0RG_1LD0LF_0LB0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD1RE_0RA0LG_1RD0RF_0RB0LF_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5187_24 : ~halts (TM_from_str "1RB1LC_1RC1LE_0LD0LF_0LE1LD_0RE0LA_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_0RD0RF_0RE1RD_0LE0RA_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
