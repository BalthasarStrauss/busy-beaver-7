(* CTL7D_2502.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2502) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_1RG1RF_1RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_1LG1LF_1LD0RD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA0RF_1RG---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RD_1LA0RC_1LA0LF_1LG---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RA1LG_---0LD_1LF0RC_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LA1RG_---0RD_1RF0LC_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_0RE0LB_1LF1LA_0RG0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---0RD_0LE0RB_1RF1RA_0LG0RE_1RE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RF0LD_0RE0LC_0LF---_1RA1RB_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LF0RD_0LE0RC_0RF---_1LA1LB_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_0LF1RF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_0RF1LF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_06 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RB1RB_1RF1LE_1LC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LB1LB_1LF1RE_1RC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA0LD_0LB0LF_1RA0RB_1LD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA0RD_0RB0RF_1LA0LB_1RD0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RE0LD_0LB0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0LE0RD_0RB0RF_1LA1LA_1RD1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD1LB_0RE1RA_1RF1RD_0LD---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD1RB_0LE1LA_1LF1LD_0RD---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE1LD_0RE1LE_1LF0LC_0RB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE1RD_0LE1RE_1RF0RC_0LB1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC1LF_1LE1RA_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC1RF_1RE1LA_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1RE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1LE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1RG1LA_0LF1LE_1RD0LD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_1LG1RA_0RF1RE_1LD0RD_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2502_15 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD0RG_1LE1RB_1RA0LF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1LD0LG_1RE1LB_1LA0RF_1RE0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_16 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_1LE1RE_1LF0LD_0RG0LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0LD---_1RE1LE_1RF0RD_0LG0RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_17 : ~halts (TM_from_str "1RB0RE_1RC1LE_0RD1RA_0LE1RF_1LB0LB_0RG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_0LD1LA_0RE1LF_1RB0RB_0LG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2502_18 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RG_1RG1LE_0LF0LE_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LG_1LG1RE_0RF0RE_0LA1RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_19 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE1LE_1LC0RG_0RD1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_0RE1RE_1RC0LG_0LD1LF_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_20 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB0LG_1RA0RG_---0RA_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB0RG_1LA0LG_---0LA_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_21 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RA0LD_1LE1RD_1LC1LB_---1RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1LA0RD_1RE1LD_1RC1RB_---1LG_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2502_22 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE1RD_1RG0LA_0RD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE1LD_1LG0RA_0LD0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_23 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LE1RD_0RC0RA_1LF1LG_0RC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RE1LD_0LC0LA_1RF1RG_0LC0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2502_24 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_0RG1LE_0LA0LF_1RA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RA1RC_0LG1RE_0RA0RF_1LA1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
