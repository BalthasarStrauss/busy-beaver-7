(* CTL7D_4446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LC_0LE0RF_1RA1LG_1RE1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RC_0RE0LF_1LA1RG_1LE1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_01 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LC0LD_0LE1LD_1RF---_1RA0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_1RC0RD_0RE1RD_1LF---_1LA0LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1RE---_1RF1LE_0RB1RC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LA_1LE---_1LF1RE_0LB1LC_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_0LE1LA_0RF1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_0RE1RA_0LF1RC_1RE1LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RF1LE_0LF1LE_1LA1RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LF1RE_0RF1RE_1RA1LA_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4446_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RC_1LE1RD_0LF0LA_0LA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LC_1RE1LD_0RF0RA_0RA0LD_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4446_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD---_0LF1RE_0RG1RD_0LG1LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD---_0RF1LE_0LG1LD_0RG1RF_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LC_1LA0LE_---1LA_0RF1RD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RC_1RA0RE_---1RA_0LF1LD_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_08 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1RA1LD_1LG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1LA1RD_1RG---_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_09 : ~halts (TM_from_str "1RB0RA_1LB0RC_0RA0LD_1LE0LF_1LF1LB_1RC0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_0LA0RD_1RE0RF_1RF1RB_1LC0RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_10 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0LE_0LA1RB_1LE1LF_1LG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0RE_0RA1LB_1RE1RF_1RG---_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0LD_0RE0LB_1RF0RC_1LG0RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RF0RD_0LE0RB_1LF0LC_1RG0LE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RD1LD_1RA0RA_0LF1LC_1LF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LD1RD_1LA0LA_0RF1RC_1RF1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4446_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0LD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4446_14 : ~halts (TM_from_str "1RB0RE_1RC1LE_0RD1RG_1LE0RF_1LF0LE_1LC1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_0LD1LG_1RE0LF_1RF0RE_1RC1LB_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD0LC_0LE0LG_1RA---_1RF1RA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD0RC_0RE0RG_1LA---_1LF1LA_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_16 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF1LD_1RD1LE_1RC1LB_1RA---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF1RD_1LD1RE_1LC1RB_1LA---_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RC1RD_1LE0LA_1LF0LE_1LG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LB_1LC1LD_1RE0RA_1RF0RE_1RG0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_18 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LC0LD_0LE1LD_1RF---_1RG0RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RF_1RC0RD_0RE1RD_1LF---_1LG0LF_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_19 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD1LG_0RE1RF_1LA0LB_1LB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_1LD1RG_0LE1LF_1RA0RB_1RB1LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_20 : ~halts (TM_from_str "1RB1LC_1LC0LB_0LD0RA_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_0RD0LA_1LE---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_21 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RC1LA_1LE0RE_1RG0LF_0RD1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_1LC1RA_1RE0LE_1LG0RF_0LD1RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_22 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB0LC_---0LE_0LB0LF_0LC0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB0RC_---0RE_0RB0RF_0RC0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_23 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1LF1LE_0LA0LD_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LA_1RF1RE_0RA0RD_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4446_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1RF_0RA0LF_1RG0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1LF_0LA0RF_1LG0RE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
