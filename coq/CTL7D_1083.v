(* CTL7D_1083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1083) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_00 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LD0LD_1LA0RF_0RA1RE_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RD0RD_1RA0LF_0LA1LE_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0RF1RE_---0RF_1RD1RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_0LF1LE_---0LF_1LD1LG_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_---1LD_0LE0RF_0LF0LE_1RF1LG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_---1RD_0RE0LF_0RF0RE_1LF1RG_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LF_0RA1RG_1LD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LE0RD_1RA0RF_0LA1LG_1RD1RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LC_0RA0RC_0RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_0RC1RC_0LA0LC_0LG0LB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_05 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LB0LD_0LF1RE_0RD1RA_1LG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RB0RD_0RF1LE_0LD1LA_1RG---_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_06 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RD_1RE0LB_1RA0RF_1RG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LD_1LE0RB_1LA0LF_1LG---_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_07 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_1LE0LF_1LC1LD_0LG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_1RE0RF_1RC1RD_0RG1RA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_08 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_1LE0LF_1LC1LD_1LG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_1RE0RF_1RC1RD_1RG1RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1083_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LA_1LA0LD_1RF0RE_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RA_1RA0RD_1LF0LE_1LA1LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_10 : ~halts (TM_from_str "1RB0LC_1RC1LB_0LD0RE_0LG1LC_---1RF_1LD1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_0RD0LE_0RG1RC_---1LF_1RD1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_11 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RE_1LF0LE_1LG0RF_1RC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LE_1RF0RE_1RG0LF_1LC0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LE_1LA1LD_---0RF_0RG0RD_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RE_1RA1RD_---0LF_0LG0LD_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LC_0LE0LD_1RE0RA_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RC_0RE0RD_1LE0LA_1LG1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_---1LE_0LD1LA_1RG0RB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_---1RE_0RD1RA_1LG0LB_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_15 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1LD_1RE0LE_0RF1LA_1LC1RE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RG1RD_1LE0RE_0LF1RA_1RC1LE_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_16 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RC0LD_1LA---_1RF0RA_1LG1LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_0LC0RD_1RA---_1LF0LA_1RG1RB_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_17 : ~halts (TM_from_str "1RB0LD_0LC0RF_0RD1LB_1RE1LG_1RA0RE_---0LB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_0LD1RB_1LE1RG_1LA0LE_---0RB_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_18 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RA1LC_---1RE_1LF0RB_0RA1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LA1RC_---1LE_1RF0LB_0LA1RG_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_19 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RE1LD_0LB1LF_0RA0RG_1LB0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0LE1RD_0RB1RF_0LA0LG_1RB0LE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_20 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RG_1LE1LD_0RF0LB_1RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LG_1RE1RD_0LF0RB_1LA1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_21 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LB1RD_1RE1LG_1LF1RB_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RB1LD_1LE1RG_1RF1LB_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_22 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC1RD_1RE0LA_1RB1RE_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC1LD_1LE0RA_1LB1LE_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_23 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD1RA_1RE1LG_1RF---_0LG1LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1LD1LA_1LE1RG_1LF---_0RG1RB_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1083_24 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LC1RD_0LF1LE_1LG1LA_1LA0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RC1LD_0RF1RE_1RG1RA_1RA0LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
