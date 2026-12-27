(* CTL7D_4487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_00 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_1LG0LF_1RA1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LD_1RG0RF_1LA1RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4487_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LD0LB_1LE1LF_1RA0LE_0LG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RD0RB_1RE1RF_1LA0RE_0RG---_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_02 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_0LF1LE_1RA---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_0RF1RE_1LA---_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1LA_0LD1LE_1LF0LE_0RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1RA_0RD1RE_1RF0RE_0LG---_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_04 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC1LD_0LE---_1LF0LD_1RG0RA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC1RD_0RE---_1RF0RD_1LG0LA_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_05 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1RG_---0LE_0LE1LF_0LA0LF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LB_1RD1LG_---0RE_0RE1RF_0RA0RF_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_06 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA1LD_---0RA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA1RD_---0LA_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LG1LD_1RB0RA_1RD0LB_1LB0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RG1RD_1LB0LA_1LD0RB_1RB0LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_08 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LC0LD_1LE1LD_1RA---_0LE0LC_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RC0RD_1RE1RD_1LA---_0RE0RC_0LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA0LE_0RF0LF_0RC1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA0RE_0LF0RF_0LC1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE1LD_1LA---_1RF0LC_0LA0RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE1RD_1RA---_1LF0RC_0RA0LA_0RB0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LG0LD_1RA0LE_0RF0LF_0RC1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RG0RD_1LA0RE_0LF0RF_0LC1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RF0LF_0RC1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LF0RF_0LC1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_0RB1RF_0LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_0LB1LF_0RB1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4487_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LC1LD_1LA1RG_1RA1RF_0RD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RC1RD_1RA1LG_1LA1LF_0LD0LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_15 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RB0LD_0RD0LB_1RF1RC_1RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LB0RD_0LD0RB_1LF1LC_1LG---_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_16 : ~halts (TM_from_str "1RB1LB_0LC1LG_0RC1LD_1RE0LF_1RF0RE_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_0LC1RD_1LE0RF_1LF0LE_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_17 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LE0RD_1RF1LE_1RF0LG_---1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RE0LD_1LF1RE_1LF0RG_---1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_18 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_0RA0LE_0LF1LC_1LG0LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_0LA0RE_0RF1RC_1RG0RG_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4487_19 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LC_0RB1LE_1RF0RF_1LE1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RC_0LB1RE_1LF0LF_1RE1LA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_20 : ~halts (TM_from_str "1RB1LD_1LC0LB_0LE1RA_0LD1LB_1RF---_0RF0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0RE1LA_0RD1RB_1LF---_0LF0LG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD1LB_0RA0LE_1LG1LF_0RG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD1RB_0LA0RE_1RG1RF_0LG---_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_22 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD0LB_---1RE_1LE1RA_0LG0RD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD0RB_---1LE_1RE1LA_0RG0LD_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_23 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LE0LF_0RB0LB_---1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LC_1RE0RF_0LB0RB_---1RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4487_24 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1LC_1LE1LF_1LF1RE_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD1RC_1RE1RF_1RF1LE_1LA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
