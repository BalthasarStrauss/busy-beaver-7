(* CTL7D_2744.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2744) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA1LD_1LA0LC_0RG0RD_0LD1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA1RD_1RA0RC_0LG0LD_0RD1LD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LC_1RF0LE_1LC1RF_1RE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RC_1LF0RE_1RC1LF_1LE0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_0LA1LD_---0LF_1RA0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_0RA1RD_---0RF_1LA0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_03 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LC_1RF1RE_1LC---_0RG0RC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RC_1LF1LE_1RC---_0LG0LC_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0LA0RE_1LA1LE_1LE0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_0RA0LE_1RA1RE_1RE0RG_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_05 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RF1RG_0LC1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LF1LG_0RC1RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2744_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RA_0RE0LB_0LE1LA_0LA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LA_0LE0RB_0RE1RA_0RA1RF_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LA_1RE1RB_1LC0LD_0RE1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RA_1LE1LB_1RC0RD_0LE1RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RC_0LE0LA_1LD1LB_1LG0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LC_0RE0RA_1RD1RB_1RG0RB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_1LA1LC_1LB---_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_1RA1RC_1RB---_0LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0LG0RB_1LF0RB_0LG1LE_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0RG0LB_1RF0LB_0RG1RE_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_11 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LA_1LE0RC_---1LF_1LA1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LD1RA_1RE0LC_---1RF_1RA1RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LE0LD_1LA---_1RF0RF_1LG0RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RE0RD_1RA---_1LF0LF_1RG0LA_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LF1RD_1RE---_1RC0LG_1LA0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RF1LD_1LE---_1LC0RG_1RA0RF_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1RD_1LE---_1RF1LA_1RC1RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LA1LD_1RE---_1LF1RA_1LC1LB_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_15 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_16 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE0LF_1LF1RC_0LG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_1RE0RF_1RF1LC_0RG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_17 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RA_1RE0LD_1LF1RC_1LB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1RD1LA_1LE0RD_1RF1LC_1RB1RF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_18 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA---_1RE0RA_1RF0RG_1LA0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA---_1LE0LA_1LF0LG_1RA0RG_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_19 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_1LE0LE_1RB0LF_1RC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_1RE0RE_1LB0RF_1LC0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_20 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD0LF_1LE0RG_1LC1LE_1LA---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD0RF_1RE0LG_1RC1RE_1RA---_0LB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_21 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1RF_1LE0LE_0LA1LD_1RB0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD1LF_1RE0RE_0RA1RD_1LB0LC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_22 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1LF1LD_0LA1LF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1RF1RD_0RA1RF_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_23 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD0RD_0RE1LC_0LF0RF_1LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD0LD_0LE1RC_0RF0LF_1RG---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2744_24 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1LD_0LE---_1LA1LE_1RE0RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1RD_0RE---_1RA1RE_1LE0LA_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
