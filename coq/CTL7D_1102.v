(* CTL7D_1102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1102_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0RE_0RD1LF_1RE0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0LE_0LD1RF_1LE0RA_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1LC_1LA0RC_---1LF_0RF0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD1RC_1RA0LC_---1RF_0LF0RG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_02 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RE1RD_1LA1RC_1RF0RG_---1LC_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LE1LD_1RA1LC_1LF0LG_---1RC_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_03 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RE1LD_1RA0LA_1RF0LB_0RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_0LE1RD_1LA0RA_1LF0RB_0LG---_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_04 : ~halts (TM_from_str "1RB1LB_0RC1LG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_05 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LD0LD_1RE0LC_0RF0RG_1LC---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RD0RD_1LE0RC_0LF0LG_1RC---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_06 : ~halts (TM_from_str "1RB1LB_1LC0LC_1RF1LD_1RE0LA_---1RC_0RD0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_1LF1RD_1LE0RA_---1LC_0LD0LG_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RD1LD_1LA0LG_1RF1RB_1RB0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LD1RD_1RA0RG_1LF1LB_1LB0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_10 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RF0LD_1LA0LG_---1LB_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1LF0RD_1RA0RG_---1RB_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_11 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD0LB_1RA0LF_0LA0RD_1LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD0RB_1LA0RF_0RA0LD_1RG0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LA0RF_0RG0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RA0LF_0LG0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_13 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LE0RF_0RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RE0LF_0LG0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1102_14 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RB0LD_1RE0LE_1LF0LA_---0RA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LB0RD_1LE0RE_1RF0RA_---0LA_1LC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_15 : ~halts (TM_from_str "1RB1LB_1RC---_0RD1LD_1LE1RD_1LF0RG_0LA0LE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_0LD1RD_1RE1LD_1RF0LG_0RA0RE_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_16 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RC_0LF1LE_1LG0LA_0RB0LD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LC_0RF1RE_1RG0RA_0LB0RD_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_17 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_1LE0LB_1RF0LD_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_1RE0RB_1LF0RD_1LG1RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_18 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LE1RF_0LD0RD_1LA0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_1RE1LF_0RD0LD_1RA0LG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_19 : ~halts (TM_from_str "1RB1LB_1RC0LD_1RD1RC_1LE0RF_1LA1LF_1LG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1LD1LC_1RE0LF_1RA1RF_1RG0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1102_20 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0LE_0LE0RC_1LC0LA_1RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0RE_0RE0LC_1RC0RA_1LC1RG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_21 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RB_1LE0RG_1LF1RE_0LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LB_1RE0LG_1RF1LE_0RB0RA_0RA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_22 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0RA_---0LE_1LF1LE_0LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RA0LA_---0RE_1RF1RE_0RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_23 : ~halts (TM_from_str "1RB1LB_1RC1RD_0RD0LC_1LE1RG_1RF---_0LG1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0LD0RC_1RE1LG_1LF---_0RG1RF_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1102_24 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1LE1LD_1RF1LE_0RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1RE1RD_1LF1RE_0LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
