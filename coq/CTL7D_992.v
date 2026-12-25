(* CTL7D_992.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 992) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_00 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1LE_0LA0LB_0LA0RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0LF_---1RE_0RA0RB_0RA0LG_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_01 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD1RF_1RE0RB_0RF0LE_1LG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1LD1LF_1LE0LB_0LF0RE_1RG1LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_02 : ~halts (TM_from_str "1RB1LC_1RC1LF_0LD1LG_1LA1LE_1LD0RD_0RE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0RD1RG_1RA1RE_1RD0LD_0LE1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RE_1LE0LA_0RB1RG_0LF1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0LE_1RE0RA_0LB1LG_0RF1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_992_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_0LB0LA_---0LF_1LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1LE_0RB0RA_---0RF_1RA1LG_0LF0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_992_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_0LB0LA_---0RF_1LA1RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1LE_0RB0RA_---0LF_1RA1LG_0RG0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_992_06 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_0LB0LA_---0RF_1LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1LE_0RB0RA_---0LF_1RA1LG_0LF0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_992_07 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_0LB0LA_---0RF_1LA1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1LE_0RB0RA_---0LF_1RA1LG_1RC0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_08 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0LG_1LE0RF_0RG0LB_1LE1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0RG_1RE0LF_0LG0RB_1RE1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_09 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD1RG_1LD0LE_1LA0LE_---0RC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD1LG_1RD0RE_1RA0RE_---0LC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD1RG_1LE0LE_1LA0LE_---0RC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD1LG_1RE0RE_1RA0RE_---0LC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_11 : ~halts (TM_from_str "1RB1LC_1RC1LG_0LA1LD_0LB0RE_1LB0RF_0RA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_0RA1RD_0RB0LE_1RB0LF_0LA1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_12 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LA0RD_0LF0RE_0RB1RD_1RB0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_1RA0LD_0RF0LE_0LB1LD_1LB0RC_---0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_13 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LA1LD_1RE0LG_0RD0RF_---1RB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_1RA1RD_1LE0RG_0LD0LF_---1LB_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_14 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0LG_---1LE_1LB1LF_1RF0RA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0RG_---1RE_1RB1RF_1LF0LA_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_15 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0LG_---1LE_1LB1LF_1RF0RA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0RG_---1RE_1RB1RF_1LF0LA_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_16 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0RG_0RE0RA_1LA1RF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0LG_0LE0LA_1RA1LF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_17 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0RG_1RE0RA_1LA1RF_---0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0LG_1LE0LA_1RA1LF_---0RA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_18 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LF_1RE0RE_1LA0RF_1RG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1LD0RF_1LE0LE_1RA0LF_1LG0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_19 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0RF_1LE1RE_1LA0LC_1LD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_0RD0LF_1RE1LE_1RA0RC_1RD1LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_20 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LD_1LE0RA_1RF0LC_0LD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RD_1RE0LA_1LF0RC_0RD1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_21 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LG_1LE0RA_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RG_1RE0LA_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_22 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1RE1RG_1RD1RF_---0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1LE1LG_1LD1LF_---0RD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_23 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA1LD_1LE0RB_0LA0LF_0LG---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA1RD_1RE0LB_0RA0RF_0RG---_0RA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_992_24 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RA_1LE0LC_0LF0RA_1RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LA_1RE0RC_0RF0LA_1LB0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
