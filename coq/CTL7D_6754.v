(* CTL7D_6754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_00 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RD1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_01 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD0LD_0RE1LC_1RG1LF_1RA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1RD0RD_0LE1RC_1LG1RF_1LA1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_02 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD1RA_0LE0LC_---1LF_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1RD1LA_0RE0RC_---1RF_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_03 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE0LD_1LB1LB_0RG0RF_1RA---_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE0RD_1RB1RB_0LG0LF_1LA---_0RB1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_04 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RE1LB_1LA0RF_1RA---_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LE1RB_1RA0LF_1LA---_1RE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_05 : ~halts (TM_from_str "1RB1RC_1LA1RA_---0RD_1RE0RE_0LF1RD_0RG1LF_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_---0LD_1LE0LE_0RF1LD_0LG1RF_1LB1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_06 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_0LC0LA_1RB0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_0RC0RA_1LB0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_07 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1RG0LE_1LF0RC_0LC1LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1LG0RE_1RF0LC_0RC1RE_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6754_08 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD0RC_1LE1LF_1RA0LF_0RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD0LC_1RE1RF_1LA0RF_0LB0RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_09 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RF0RB_1LE0RB_1LC0LB_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0LF0LB_1RE0LB_1RC0RB_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_10 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RF0RB_1RB1LE_1LC0LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0LF0LB_1LB1RE_1RC0RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6754_11 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG0LD_1RE0LC_0RF---_1LA1LG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG0RD_1LE0RC_0LF---_1RA1RG_0LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6754_12 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA0LD_1LE1LD_1LF1LG_0LB---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA0RD_1RE1RD_1RF1RG_0RB---_1LB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_13 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LF0LD_1LE1RE_0RA0LB_1RA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RF0RD_1RE1LE_0LA0RB_1LA1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6754_14 : ~halts (TM_from_str "1RB1RC_1RC0LA_0LC1LD_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RA_0RC1RD_---0RE_1RF0LG_1LG0RF_1RB0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_15 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1LD1LA_---0RF_0RD0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LE_1RD1RA_---0LF_0LD0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_16 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1RF_0LB1LE_1RA0LD_0RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD1LF_0RB1RE_1LA0RD_0LG1LE_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_17 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LC0RD_---0RE_0RF0LF_1LF1LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RC0LD_---0LE_0LF0RF_1RF1RA_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_18 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_1LC1LA_---0RF_0RD0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LE_1RC1RA_---0LF_0LD0RD_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_19 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LC1LA_---0RF_0RD0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LE_1RC1RA_---0LF_0LD0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_20 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LC_0RB1LC_1RF0RE_0RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0RC_0LB1RC_1LF0LE_0LA1LG_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_21 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1LE_1LC1RA_0RD0LB_---1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD1RE_1RC1LA_0LD0RB_---1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6754_22 : ~halts (TM_from_str "1RB1RD_0RC1RE_0RD0RA_0LE1RG_1LE0LF_1LC0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_0LD0LA_0RE1LG_1RE0RF_1RC0LD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_23 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD1RA_0LB---_1RF0LB_1LG0RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_1RD1LA_0RB---_1LF0RB_1RG0LB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6754_24 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD1RA_0LB---_1RF1RF_1LG0RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_1RD1LA_0RB---_1LF1LF_1RG0LB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
