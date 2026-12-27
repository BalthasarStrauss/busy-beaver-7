(* CTL7D_2754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_00 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA0LD_1RE0LE_0RB0LG_0RD1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA0RD_1LE0RE_0LB0RG_0LD1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_01 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LD0RD_1RF1RE_1LF---_0RA0LB_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_0RD0LD_1LF1LE_1RF---_0LA0RB_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_02 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1RE0LG_1LF0LA_0LC1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1LE0RG_1RF0RA_0RC1RD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE---_0RE0LF_1LA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE---_0LE0RF_1RA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LA1RE_0LG1LF_0LD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RA1LE_0RG1RF_0RD0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC1LF_1LF0RG_1LA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC1RF_1RF0LG_1RA---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LC_0RB1LG_1LF0RC_1RG---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RC_0LB1RG_1RF0LC_1LG---_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1RE0LE_1RF0LG_1LA1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1LE0RE_1LF0RG_1RA1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_09 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD0RC_1RE0LD_1RF1RA_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD0LC_1LE0RD_1LF1LA_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_10 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD0RB_1RE1LC_0LA0RF_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD0LB_1LE1RC_0RA0LF_0RG1LF_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD1RF_---0LE_1RA1LB_0LA0RG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD1LF_---0RE_1LA1RB_0RA0LG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_12 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0LB_0RE0RB_1LF---_1LG1LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0RB_0LE0LB_1RF---_1RG1RB_1LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_13 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1LG0LE_1LA0LF_1RD1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1RG0RE_1RA0RF_1LD1RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_14 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RB_1LA0LE_0RA1LF_0LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LB_1RA0RE_0LA1RF_0RC0RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_15 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1LE0LD_1LA0LD_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1RE0RD_1RA0RD_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1LF_1LE1LA_1RG0LD_0RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1RF_1RE1RA_1LG0RD_0LG0LE_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA1RG_0LD0LE_1LF1LA_1RC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0RA1LG_0RD0RE_1RF1RA_1LC0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2754_18 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RF_1RG1LE_1LB0LE_0RG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LF_1LG1RE_1RB0RE_0LG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_20 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_1LE0LE_0RF1LF_1RA0LD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_1RE0RE_0LF1RF_1LA0RD_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_21 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RB1LD_1LC0RA_0RF1RA_---1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LB1RD_1RC0LA_0LF1LA_---1LG_1RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_22 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1LB1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1RB1RG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_23 : ~halts (TM_from_str "1RB1LB_0RC1RE_0LD0RF_1LE---_1RG0LF_1LC0LA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LE_0RD0LF_1RE---_1LG0RF_1RC0RA_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2754_24 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD1LC_1LE0RA_1RC0LF_0LE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD1RC_1RE0LA_1LC0RF_0RE1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
