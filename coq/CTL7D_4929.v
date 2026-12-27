(* CTL7D_4929.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4929) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4929_00 : ~halts (TM_from_str "1RB1LD_0RC1LF_0LD1RC_1LE1LA_0LA0LD_1RF1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RF_0RD1LC_1RE1RA_0RA0RD_1LF1LG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RD_0RE0LG_0LA1LF_1LE0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LD_0LE0RG_0RA1RF_1RE0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4929_02 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA---_1LE0RB_0LG0LF_0LD1RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA---_1RE0LB_0RG0RF_0RD1LC_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_---0RF_1LA1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_---0LF_1RA1LG_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_0LC0RF_1LF1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_0RC0LF_1RF1LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_05 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0LE_1LE1RD_1LA1LC_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0RE_1RE1LD_1RA1RC_0LG0RE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_06 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LE1LD_1LA0LG_1RF0LB_1RG---_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0RE1RD_1RA0RG_1LF0RB_1LG---_0LF0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4929_07 : ~halts (TM_from_str "1RB1LD_1LC0LE_1LD0LC_1RE0RB_1LG1RF_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1RD0RC_1LE0LB_1RG1LF_0LA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4929_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LD0LC_1RE1RG_1RF1RD_1LA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RD0RC_1LE1LG_1LF1LD_1RA0RB_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_0RG0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_0LG0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_0RD0LE_1LA---_1RG1LC_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RB_0LD0RE_1RA---_1LG1RC_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1RE0LA_0LD0RA_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1LE0RA_0RD0LA_1LG0RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RD_1RE0LA_1RC0LF_0LD1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LA1LD_1LE0RA_1LC0RF_0RD1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LA0LE_1LF1LD_1LB0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RA0RE_1RF1RD_1RB0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_14 : ~halts (TM_from_str "1RB1LD_1LC1LB_---0LD_1RE0LA_0RF0LC_1LA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---0RD_1LE0RA_0LF0RC_1RA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1RD_1LA0LA_0RF1RE_1RD1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1LD_1RA0RA_0LF1LE_1LD1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_16 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1LD_1LE0RB_1LA0RC_1RD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1RD_1RE0LB_1RA0LC_1LD0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_17 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1LD_1LE0LA_1RF0RB_1LC1RB_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---1RD_1RE0RA_1LF0LB_1RC1LB_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_18 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD1RC_1RF0LE_0LA1LB_0RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RD1LC_1LF0RE_0RA1RB_0LA0LD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_19 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE0LD_1LC0LC_1RE1RF_1RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE0RD_1RC0RC_1LE1LF_1LA1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_20 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_1RE0LA_1RB0LF_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LB_1LE0RA_1LB0RF_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_21 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LF1LC_1RC0LD_1LB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA0LE_1RF1RC_1LC0RD_1RB1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_22 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RB_0LA0LE_0LF0LB_0LC1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LB_0RA0RE_0RF0RB_0RC1RG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_23 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC0RD_1LA0RG_1LF1RB_0LA---_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC0LD_1RA0LG_1RF1LB_0RA---_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4929_24 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC0RD_1LA1RG_1LF1RB_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC0LD_1RA1LG_1RF1LB_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
