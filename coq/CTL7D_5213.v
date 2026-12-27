(* CTL7D_5213.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5213) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_00 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_1RF1LC_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_---1LE_1LF1RC_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5213_01 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RA_1LG1LE_1RC1LF_0LD1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA0LA_1RG1RE_1LC1RF_0RD1RA_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5213_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RA_1LG1LE_1RC1LF_0LD1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA0LA_1RG1RE_1LC1RF_0RD1RA_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5213_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1RF0RE_0RG0LF_1LA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1LF0LE_0LG0RF_1RA0LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5213_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1RD_1LA1LD_1RG0RF_0RC0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1LD_1RA1RD_1LG0LF_0LC0RG_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RG0LD_1LA0LF_1RC---_1RD0RB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LG0RD_1RA0RF_1LC---_1LD0LB_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_06 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RG_1LE0LF_1RC1LD_1LD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LG_1RE0RF_1LC1RD_1RD1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0LF_0LA0LE_1RD1LD_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0RF_0RA0RE_1LD1RD_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_08 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RA_0LF0LE_0LA1LD_1RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LA_0RF0RE_0RA1RD_1LA1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB1LE_---1RF_0LA0LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB1RE_---1LF_0RA0RG_0RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB1RE_0RG1LF_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB1LE_0LG1RF_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0LA1LD_0RG---_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0RA1RD_0LG---_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_0LA1LF_0LA1RG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_0RA1RF_0RA1LG_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_0LF0RE_1LD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_0RF0LE_1RD0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_14 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA1LE_1RA0RF_1LD0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA1RE_1LA0LF_1RD0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_15 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LF1RE_0RD1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RF1LE_0LD1RF_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1RF0LE_0LA0RF_0LC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1LF0RE_0RA0LF_0RC1RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_17 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LA1LD_1LC0LF_1RA0RB_1LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1RA1RD_1RC0RF_1LA0LB_1RG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_18 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1RC_0RE0LD_1LB1RF_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1LC_0LE0RD_1RB1LF_1LA0LE_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_19 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RE_1LB0RG_1RB1RF_1RD---_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LE_1RB0LG_1LB1LF_1LD---_0RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_20 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1LC_1LA1RE_0LF0RG_1RC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1RC_1RA1LE_0RF0LG_1LC1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_21 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE0LA_1RC1RF_1LG1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE0RA_1LC1LF_1RG1LG_0LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_22 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE1LF_1RC1RF_0RA1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE1RF_1LC1LF_0LA1LG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_23 : ~halts (TM_from_str "1RB0LB_1LC0LA_1LD0RA_0RE0LB_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1RD0LA_0LE0RB_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5213_24 : ~halts (TM_from_str "1RB0LB_1LC0RD_---1LD_1LE0RE_1LF1LA_0LG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_---1RD_1RE0LE_1RF1RA_0RG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
