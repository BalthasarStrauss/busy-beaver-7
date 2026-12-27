(* CTL7D_2490.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2490) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_00 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF0LD_1RE0LE_0RB1LG_1RB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF0RD_1LE0RE_0LB1RG_1LB0LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_02 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RE1LD_1LC0LF_0RA0RB_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LE1RD_1RC0RF_0LA0LB_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD1RE_0LA0LE_1LF0RB_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD1LE_0RA0RE_1RF0LB_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2490_04 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RD_1RG1LE_1RF0LA_---0RD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0LD_1LG1RE_1LF0RA_---0LD_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_05 : ~halts (TM_from_str "1RB0LA_1RC1RB_1RD0RA_1LE0RE_---0LF_1LA1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1LD0LA_1RE0LE_---0RF_1RA1RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2490_06 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RA_1LE0RA_0LF0LE_1LA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LA_1RE0LA_0RF0RE_1RA1RE_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RF_1LE0LE_0LA0LD_1LG---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1LF_1RE0RE_0RA0RD_1RG---_1LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_08 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG1RF_1RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG1LF_1LG---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_09 : ~halts (TM_from_str "1RB0LB_0RC1RD_1RD---_1LA0RE_1LF1RB_1LG0RE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1LD---_1RA0LE_1RF1LB_1RG0LE_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_10 : ~halts (TM_from_str "1RB0LB_1LC---_0LG0LD_1RE1RG_1RF1RG_0RA1LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_0RG0RD_1LE1LG_1LF1LG_0LA1RF_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_11 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1RC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1LC0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0RC_1LE0RA_1LF1RF_1LC0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0LC_1RE0LA_1RF1LF_1RC0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LC_0LE0LC_1RA0RF_1LF0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0RC_0RE0RC_1LA0LF_1RF0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1RA0LC_1RF---_1RD1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1LA0RC_1LF---_1LD1LG_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_15 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_0RA0LA_1RF0LG_1RB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RE1RD_0LA0RA_1LF0RG_1LB0LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_16 : ~halts (TM_from_str "1RB0LB_1RC0LA_0LD0RG_1RA0LE_1RD0RF_1LB---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0RD0LG_1LA0RE_1LD0LF_1RB---_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_17 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RF_1LA0LE_1RF0LF_0RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LF_1RA0RE_1LF0RF_0LC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_18 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0LC_1LE1RD_1RE1LF_---1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0RC_1RE1LD_1LE1RF_---1RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_19 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0LC_1RE0RG_1RF---_1LF0LG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0RC_1LE0LG_1LF---_1RF0RG_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2490_20 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RD_1RB0LA_1RF1LB_0RE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LD_1LB0RA_1LF1RB_0LE0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_21 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_0RE1RE_1LC1RD_0LC1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RF_0LE1LE_1RC1LD_0RC1RG_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_22 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0RD_1LE0RG_1RF1LB_1LC0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RG0LD_1RE0LG_1LF1RB_1RC0RF_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2490_23 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LD1LB_1RE1LG_0RA1RF_0RE---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1RD1RB_1LE1RG_0LA1LF_0LE---_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2490_24 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LA0LD_1RE1LE_1RA0LF_1RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1RA0RD_1LE1RE_1LA0RF_1LA1RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
