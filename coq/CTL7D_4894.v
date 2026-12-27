(* CTL7D_4894.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4894) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_00 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1LE0LD_0LF0LC_0RA1LA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1RE0RD_0RF0RC_0LA1RA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_1RG1RA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_1LG1LA_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_02 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RC_1LE0LB_1LB0LF_0LD1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LC_1RE0RB_1RB0RF_0RD1RG_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LC0LD_0RA0LE_1LF1LE_1RB0LF_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RC0RD_0LA0RE_1RF1RE_1LB0RF_1LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4894_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LG0LE_0LF0LE_1RD1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RG0RE_0RF0RE_1LD1RF_0LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1RA1RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1LA1LE_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_---1LE_1RB0LF_1RA0LE_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_---1RE_1LB0RF_1LA0RE_0LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_---1LE_1RB0LF_1RE0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_---1RE_1LB0RF_1LE0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RB1LE_1RB0LF_1RA0LE_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LB1RE_1LB0RF_1LA0RE_0LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_09 : ~halts (TM_from_str "1RB---_1RC1LE_0LD0RG_1LE1LD_1RF0LB_1RA0RB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0RD0LG_1RE1RD_1LF0RB_1LA0LB_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4894_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LE_1LA0LC_0RD1LF_0LG0RB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RE_1RA0RC_0LD1RF_0RG0LB_0RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4894_11 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RC_0RB0LE_1LG0LF_0RE1RD_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LC_0LB0RE_1RG0RF_0LE1LD_0RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_12 : ~halts (TM_from_str "1RB---_1RC1RB_0LD0RE_1LF1LC_0RG0LF_0RB1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD0LE_1RF1RC_0LG0RF_0LB1RD_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RA0LE_1LF0RE_0LD0LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LA0RE_1RF0LE_0RD0RC_1LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_14 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1RE0RC_1RF0RA_1LC0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RF_1LE0LC_1LF0LA_1RC0RG_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_15 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1RA_0LE0LD_0RG1LF_1LD0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD1LA_0RE0RD_0LG1RF_1RD0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_16 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_17 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_18 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LD_1LA1RE_0RF1RG_1RD0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RA1RD_1RA1LE_0LF1LG_1LD0LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_19 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LF1RD_1LE0RA_1RG0LB_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RF1LD_1RE0LA_1LG0RB_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_20 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LA_0RE0RC_1LF0RB_1LG0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0RA_0LE0LC_1RF0LB_1RG0RG_0RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_21 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD0RB_1LE1RF_0LG1LF_1LA1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD0LB_1RE1LF_0RG1RF_1RA1RE_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_22 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD1LG_0LD1RE_1LE1LA_0RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD1RG_0RD1LE_1RE1RA_0LG0LE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_23 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD1LG_1LE1RE_1LE1LA_0RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD1RG_1RE1LE_1RE1RA_0LG0LE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4894_24 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RA_1LE0LC_1RF0LD_0LC0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LA_1RE0RC_1LF0RD_0RC0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
