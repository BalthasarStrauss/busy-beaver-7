(* CTL7D_4157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1LA1LC_0RA0RG_1RB1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF0RD_1RA1RC_0LA0LG_1LB1LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_1LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_1RC0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0LG_1LA0LE_1RB0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0RG_1RA0RE_1LB0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0RA_0RE0LA_1RC1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0LA_0LE0RA_1LC1LF_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RA0LD_0LE0LG_0RC0LB_0RG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LA0RD_0RE0RG_0LC0RB_0LG---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4157_05 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_0RE0LG_1LB---_0LD0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_0LE0RG_1RB---_0RD0LB_1LF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4157_06 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD0LD_1RE1LB_1LA0RC_---0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LF_1LD0RD_1LE1RB_1RA0LC_---0LG_1LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_07 : ~halts (TM_from_str "1RB0LC_0LC1LD_1LA1LC_0RF1RE_0RG1RF_0RB1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1RA1RC_0LF1LE_0LG1LF_0LB1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_08 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LG1LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_---0LD_1LA1LD_1RF0LE_1RG1LA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_---0RD_1RA1RD_1LF0RE_1LG1RA_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4157_10 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LA0LB_0RC1RF_0RB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LE_0RA0RB_0LC1LF_0LB1LE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1LC_0RE1RA_0LG---_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1RC_0LE1LA_0RG---_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_1LA1LD_0RG1RF_0LB1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_1RA1RD_0LG1LF_0RB1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RC0RA_1RG1LA_---0RB_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RE_1LC0LA_1LG1RA_---0LB_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_14 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD---_1LE0RA_1RF1LB_1LB0RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD---_1RE0LA_1LF1RB_1RB0LG_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_15 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD0RF_1LE0LG_1LA1LF_1LE1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD0LF_1RE0RG_1RA1RF_1RE1LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_16 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1LF_1RE0LD_0LF1RG_---1LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD1RF_1LE0RD_0RF1LG_---1RA_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4157_17 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_1RE0RA_1LF0LE_0LG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_1LE0LA_1RF0RE_0RG1RA_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_18 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LA_1RE1RG_1RA0LF_0RA1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RA_1LE1LG_1LA0RF_0LA1RB_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LA1RD_1RB0RA_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_1RA1LD_1LB0LA_1RG1RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_1LE0LD_1LA0LG_1RB0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RG_1RE0RD_1RA0RG_1LB0LB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LG_1RE1RF_1LC1LE_1RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RG_1LE1LF_1RC1RE_1LC0RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_22 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA0RG_1LC1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA0LG_1RC1RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA0RG_1LC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA0LG_1RC1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4157_24 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RE0LD_1LF0RA_0LA0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LE0RD_1RF0LA_0RA0RG_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
