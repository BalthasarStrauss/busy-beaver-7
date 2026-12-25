(* CTL7D_702.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 702) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_---1LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_---1RD_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_---1LE_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_---1RE_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_---1LG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_---1RG_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_---1RD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_---1LD_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_0LC1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_0RC1LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RB0LB_1LE1RD_0RC0RF_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LB0RB_1RE1LD_0LC0LF_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_702_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_0LB0RG_0RA0RF_0RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LE1RD_0RB0LG_0LA0LF_0LA0LC_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_---0LD_1RE1LG_0RF1LC_1LG1RE_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_---0RD_1LE1RG_0LF1RC_1RG1LE_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD1LC_1RA0RE_0RG0LF_0LC1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RD1RC_1LA0LE_0LG0RF_0RC1RD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0LD_1RA0LF_1RC1LB_0LG0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0RD_1LA0RF_1LC1RB_0RG0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LB_1RA1RE_0LC1RC_1RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RB_1LA1LE_0RC1LC_1LB0LG_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_11 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1RC0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1LC0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0RB1LB_1RD1LE_1RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0LB1RB_1LD1RE_1LA0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_13 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_1RE0LF_0RE1LB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_1LE0RF_0LE1RB_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_14 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB1LD_1LC0LC_1RA1RE_1RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LB1RD_1RC0RC_1LA1LE_1LG1LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_15 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE0LD_1LB0LG_1RE0RA_0LA---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE0RD_1RB0RG_1LE0LA_0RA---_1LG0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_16 : ~halts (TM_from_str "1RB0RF_1LC0LF_---0LD_1RD1LE_1LF0LC_1LA1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_---0RD_1LD1RE_1RF0RC_1RA1LG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_17 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA0LD_0LE1LD_0LB1RG_1RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA0RD_0RE1RD_0RB1LG_1LC0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_18 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD1LB_0RG1RE_0RA1RD_0LA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD1RB_0LG1LE_0LA1LD_0RA1RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_19 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RE1LD_1LB0LC_1RE0RA_1RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LE1RD_1RB0RC_1LE0LA_1LG1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_20 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE1LG_1RB---_1RA1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_1RE1RG_1LB---_1LA1LF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_21 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LG0LD_1RE0LC_0LE1RA_---0RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RG0RD_1LE0RC_0RE1LA_---0LD_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_22 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LG0LD_1RE0LC_1RB1RA_---0RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RG0RD_1LE0RC_1LB1LA_---0LD_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_23 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RB1LD_0LE0LC_1RA1LG_1RA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LB1RD_0RE0RC_1LA1RG_1LA1LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_702_24 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RE0LD_1RC0LA_---1RA_1LB0RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LE0RD_1LC0RA_---1LA_1RB0LG_0RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
