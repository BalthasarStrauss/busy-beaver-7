(* CTL7D_2957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA0LD_0RC1LF_1RC0RE_1LF0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA0RD_0LC1RF_1LC0LE_1RF0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LD_0RA0LE_1LF1LG_1LD1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LD0RD_0LA0RE_1RF1RG_1RD1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_1LE---_1RB1LG_0RE0RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_1RE---_1LB1RG_0LE0LE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_03 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LC_0RC1RF_1RE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RA_1LE1RC_0LC1LF_1LE0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_04 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1LC_0RG1RE_0RB1RF_1LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA1RC_0LG1LE_0LB1LF_1RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_0RD1LA_1LE0RE_0LF1LA_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0LD1RA_1RE0LE_0RF1RA_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LE0LD_0RF1LF_---1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_1RE0RD_0LF1RF_---1RG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_07 : ~halts (TM_from_str "1RB0LD_0LC---_0LE1LD_1LE1LC_0RF1LA_1RG1RF_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RE1RD_1RE1RC_0LF1RA_1LG1LF_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_08 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_09 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RB1RF_0LF1LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LB1LF_0RF1RG_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_1RF0LA_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_1LF0RA_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_11 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LE_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RE_1LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB1RF_1LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB1LF_1RG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2957_13 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RE_1RE0LA_0RF0RG_1RC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LE_1LE0RA_0LF0LG_1LC1LF_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2957_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RA_1LB1RF_1LF0RC_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LA_1RB1LF_1RF0LC_0LA0RG_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_15 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD---_1RE0LG_0RF0RA_1LG0LC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD---_1LE0RG_0LF0LA_1RG0RC_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_16 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0RF_1LE1LE_0LA0LE_1LA---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1LD0LF_1RE1RE_0RA0RE_1RA---_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_17 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RG_1RE1LD_0RA0LF_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD1LG_1LE1RD_0LA0RF_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_18 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RD_0RF0RE_0LF0LG_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LD_0LF0LE_0RF0RG_0RG---_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_1LE0RF_1RB1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_1RE0LF_1LB1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_20 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_0LF1RG_---0RA_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_0RF1LG_---0LA_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_21 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LE1LC_---0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RE1RC_---0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_22 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RF_1LE1LD_0RC0LE_---0RB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1LF_1RE1RD_0LC0RE_---0LB_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_23 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE0RD_1LA1RC_0RA0LF_1LG---_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RE0LD_1RA1LC_0LA0RF_1RG---_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2957_24 : ~halts (TM_from_str "1RB0LD_1LC0RC_---1RA_1RG1LE_1LF1LD_0RA1LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_---1LA_1LG1RE_1RF1RD_0LA1RD_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
