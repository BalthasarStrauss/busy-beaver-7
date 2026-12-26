(* CTL7D_1966.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1966) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_00 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RD1LB_1LD1RE_1RA0RF_0RD1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1LD1RB_1RD1LE_1LA0LF_0LD1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1966_01 : ~halts (TM_from_str "1RB1RG_0LC1LB_---1LD_1LE0LD_1LF0RC_0RA1RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_---1RD_1RE0RD_1RF0LC_0LA1LA_1RD1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_02 : ~halts (TM_from_str "1RB1RG_0LC1LB_0LA0RD_1RE---_1RF0LB_1RC0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0RA0LD_1LE---_1LF0RB_1LC0LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_03 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RD0LD_0LE1LE_1RF0LA_0RG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0LD0RD_0RE1RE_1LF0RA_0LG---_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_04 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RD1LA_0RE0RA_1LC0LF_1RD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0LD1RA_0LE0LA_1RC0RF_1LD0RG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RD1LA_0RE0RA_1LC0LF_1RD1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0LD1RA_0LE0LA_1RC0RF_1LD1RC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_06 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RF1RD_0LE0RG_1RC0LB_1RA---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0LF1LD_0RE0LG_1LC0RB_1LA---_1LE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_07 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LA_1LE0RE_1RF0LE_1RA---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RA_1RE0LE_1LF0RE_1LA---_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_08 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LA_1RE1LF_1RB0RF_0RA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RA_1LE1RF_1LB0LF_0LA0LB_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_09 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_0RE1RD_1LA1RF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_0LE1LD_1RA1LF_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_10 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_1RE0LB_---0RF_1RA0RB_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_1LE0RB_---0LF_1LA0LB_0RE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_11 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RE0LD_1LB0RD_0RF1RA_1LA1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LE0RD_1RB0LD_0LF1LA_1RA1LC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_12 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RE1LD_0LE0LF_0RF---_1RA0LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LE1RD_0RE0RF_0LF---_1LA0RC_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1966_13 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RE1LD_1LC1LA_1LG1RF_---0RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LE1RD_1RC1RA_1RG1LF_---0LA_1LF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_14 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_0LE1LE_1RF0LA_0RG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_0RE1RE_1LF0RA_0LG---_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_15 : ~halts (TM_from_str "1RB1RG_0LC1LC_0LD1LB_1RE0RA_1RD1LF_---1LE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_0RD1RB_1LE0LA_1LD1RF_---1RE_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_16 : ~halts (TM_from_str "1RB1RG_0LC1LC_0LE1LD_0RB0LC_1RF0LE_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_0RE1RD_0LB0RC_1LF0RE_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_17 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RD1LD_0LE0LC_1RF0LE_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_1LD1RD_0RE0RC_1LF0RE_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_18 : ~halts (TM_from_str "1RB1RG_0LC1LD_---0RD_1LE0RA_0LF0RB_1RA0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_---0LD_1RE0LA_0RF0LB_1LA0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_19 : ~halts (TM_from_str "1RB1RG_0LC1LD_---0RD_1LE0RA_0LF1LE_1RA0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_---0LD_1RE0LA_0RF1RE_1LA0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_20 : ~halts (TM_from_str "1RB1RG_0LC1LD_0RA1LA_---1LE_1LF0LC_1RC0RD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_0LA1RA_---1RE_1RF0RC_1LC0LD_1LF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_21 : ~halts (TM_from_str "1RB1RG_0LC1LE_---1LD_1RB1LB_1LC1LF_1RG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_---1RD_1LB1RB_1RC1RF_1LG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_22 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RA0LD_1LE0RF_1LB0RF_0RC1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_0LA0RD_1RE0LF_1RB0LF_0LC1LE_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_23 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RF1LD_0RE0LB_1LD1RA_1RD1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_0LF1RD_0LE0RB_1RD1LA_1LD1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1966_24 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
