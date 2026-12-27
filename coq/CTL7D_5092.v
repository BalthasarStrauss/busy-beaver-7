(* CTL7D_5092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5092) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RB_1RA0LE_0LG1LA_0LD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LB_1LA0RE_0RG1RA_0RD0RF_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_01 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RA_1LE0LD_1LA1LE_1RG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LA_1RE0RD_1RA1RE_1LG1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RE_1LG1LC_0RG1LB_---0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LE_1RG1RC_0LG1RB_---0RD_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_03 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_0RB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_0LB1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_04 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1LA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1RA1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_05 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1LA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1RA1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_06 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1LB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1RB1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_07 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1LB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1RB1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5092_08 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1RF0LB_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1LF0RB_1LG1LF_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_09 : ~halts (TM_from_str "1RB1RC_1RC1LD_1RD---_1RE0RG_1LF0RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1LD---_1LE0LG_1RF0LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_10 : ~halts (TM_from_str "1RB1RC_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_11 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_0LF0LF_1LB1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_0RF0RF_1RB1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_12 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_1RE0LF_1LB1LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_1LE0RF_1RB1RG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_13 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_1RG0LF_1LB1LC_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_1LG0RF_1RB1RC_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_14 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_1RG0LF_1LB1LC_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_1LG0RF_1RB1RC_1RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_15 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_1LG0LE_1RD0LF_1LB1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_1RG0RE_1LD0RF_1RB1RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_16 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0LF_0RE---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0RF_0LE---_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_17 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0LF_1LB---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0RF_1RB---_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_18 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG0RF_1RF1LD_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG0LF_1LF1RD_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_19 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG1RF_0LF0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG1LF_0RF0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_20 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_0LG1RF_1RE1LC_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_0RG1LF_1LE1RC_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_21 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_1RF1RF_0LF0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_1LF1LF_0RF0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_22 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0RE_0LF1LE_0LG0RE_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0LE_0RF1RE_0RG0LE_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_23 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LD1LB_0RE0LA_1LF1RA_1LG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1RD1RB_0LE0RA_1RF1LA_1RG0LC_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5092_24 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LG1LD_1LE0LC_1RF1LE_1RA0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LE_0RG1RD_1RE0RC_1LF1RE_1LA0LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
