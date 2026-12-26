(* CTL7D_1253.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1253) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_00 : ~halts (TM_from_str "1RB1LG_0LC1LA_---1RD_1LE0LA_1RF1LE_1LB0RE_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_---1LD_1RE0RA_1LF1RE_1RB0LE_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_01 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LE0RD_1LB1RD_1RF0LF_1LC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_1RE0LD_1RB1LD_1LF0RF_1RC1LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_02 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LE0RD_1LB1RD_1RF1RF_1LC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_1RE0LD_1RB1LD_1LF1LF_1RC1LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_03 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RC0RD_1RE0RB_1RF0LF_0LA1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1LC0LD_1LE0LB_1LF0RF_0RA1RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_04 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE1LC_1LC0RF_1LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1RA_0LE1RC_1RC0LF_1RE0LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_05 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF1LD_1RE0RC_1LA0RB_1RD---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1LF1RD_1LE0LC_1RA0LB_1LD---_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_06 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LC1LA_0LD1RE_0RF0RE_1RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RC1RA_0RD1LE_0LF0LE_1LA0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_07 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_1LC0LD_---0RF_1LC1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_1RC0RD_---0LF_1RC1LF_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_08 : ~halts (TM_from_str "1RB1LG_0LC1LE_0LD1LC_1RE---_1RF0RE_1RB0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_0RD1RC_1LE---_1LF0LE_1LB0RA_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_09 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1RC_1RF1LA_0LB0LE_---0RC_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1LC_1LF1RA_0RB0RE_---0LC_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_10 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1RC_1RF1LA_0LB0LE_---0RC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1LC_1LF1RA_0RB0RE_---0LC_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_11 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RC0RD_1LE0RF_1LA0LB_1LB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1LC0LD_1RE0LF_1RA0RB_1RB1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_12 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RF1RD_1LB0LE_1LB1LA_0RC0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1LF1LD_1RB0RE_1RB1RA_0LC0LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_13 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LD1LC_0LE0RA_1LF0LB_1LA---_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_1RD1RC_0RE0LA_1RF0RB_1RA---_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_14 : ~halts (TM_from_str "1RB1LG_0LC1RA_1RD1LC_---0RE_1LA0LF_1LE0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_1LD1RC_---0LE_1RA0RF_1RE0RG_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_15 : ~halts (TM_from_str "1RB1LG_0LC1RD_---0LD_1LE0RF_0LF0RA_0RG0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_---0RD_1RE0LF_0RF0LA_0LG0RA_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_16 : ~halts (TM_from_str "1RB1LG_0LC1RD_---0LD_1LE0RF_0LF1LA_0RG0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_---0RD_1RE0LF_0RF1RA_0LG0RA_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_17 : ~halts (TM_from_str "1RB1LG_0LC1RD_---1LA_0RE0RC_1RF0RG_1RB1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_---1RA_0LE0LC_1LF0LG_1LB1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_18 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LA1LD_1LE0RF_1RE1LB_0RB1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0RA1RD_1RE0LF_1LE1RB_0LB1LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1253_19 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LD_1LC1RE_0RB1LF_---0LD_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA1RD_1RC1LE_0LB1RF_---0RD_0RF0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_20 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LD_1LC1RE_0RB1LF_---0LD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA1RD_1RC1LE_0LB1RF_---0RD_0RF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_21 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LA_1LE0RB_1RF0LD_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RF1RA_1RE0LB_1LF0RD_1RA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_22 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RD1LC_1LA0RE_1LF0RB_1LC---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1LD1RC_1RA0LE_1RF0LB_1RC---_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_23 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RF1LA_0RE0RC_1RC0RG_0LC---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1LF1RA_0LE0LC_1LC0LG_0RC---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1253_24 : ~halts (TM_from_str "1RB1LG_0LC1RE_---0LD_1LE1LA_1RF1RC_1LC0RE_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_---0RD_1RE1RA_1LF1LC_1RC0LE_1RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
