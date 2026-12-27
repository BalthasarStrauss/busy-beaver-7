(* CTL7D_5754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1LD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1RD1LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_01 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RE0LD_1LC0LC_0LF0RD_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LE0RD_1RC0RC_0RF0LD_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LF_1LF---_0RB1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_1RE1RF_1RF---_0LB1RG_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_03 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LC1LA_0RE0LF_0RC1LE_0RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RC1RA_0LE0RF_0LC1RE_0LG1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0LF_1RC0LE_0RB1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0RF_1LC0RE_0LB1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_05 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE1LB_1LA0LF_1LG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE1RB_1RA0RF_1RG---_1RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LD_1LE1LG_0RB1LF_1LC0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RD_1RE1RG_0LB1RF_1RC0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC1LA_0RG0LE_0RF1LE_---1RD_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RC1RA_0LG0RE_0LF1RE_---1LD_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LG0LE_0RB1LA_1LA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF0LD_1RG0RE_0LB1RA_1RA---_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RC0RA_1LE---_0LB1LE_0RG1LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LC0LA_1RE---_0RB1RE_0LG1RB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5754_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF0RD_0LG0LE_1LA1LB_0RB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF0LD_0RG0RE_1RA1RB_0LB1LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_11 : ~halts (TM_from_str "1RB0LD_1LC1LD_0LC1RA_1LF1RE_0RB0RE_1LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_0RC1LA_1RF1LE_0LB0LE_1RG1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_1LF1LC_0RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LA1RA_0RG1RE_1RF1RC_0LA---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_13 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RD0LC_1RA0RE_1LF1RE_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_0LD0RC_1LA0LE_1RF1LE_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_14 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_0LC0RC_0RF1RF_1LG0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_0RC0LC_0LF1LF_1RG0RB_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_15 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RA_1RF1LE_1LB0LF_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LA_1LF1RE_1RB0RF_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_16 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RG_0RB0LE_1LA0LD_---1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LG_0LB0RE_1RA0RD_---1LD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_17 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RA_1RF1LE_0LB0LF_0RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LA_1LF1RE_0RB0RF_0LA0RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LD1RA_1LF0RC_1LE0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_0RD1LA_1RF0LC_1RE0RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LA0LC_1LE0RB_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RA0RC_1RE0LB_0LG1LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_0RE0LA_0RF1RE_1LC1RG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD---_0LE0RA_0LF1LE_1RC1LG_0RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0LE1LE_0RA1LC_---1RE_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0RE1RE_0LA1RC_---1LE_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_22 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RB_1RF1LE_0RF0LA_0RA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LB_1LF1RE_0LF0RA_0LA0LB_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_23 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_0RF0RE_1RC---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_0LF0LE_1LC---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5754_24 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RF_0RD1LE_1RC0LB_1RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LF_0LD1RE_1LC0RB_1LE0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
