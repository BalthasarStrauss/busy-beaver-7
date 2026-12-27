(* CTL7D_4848.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4848) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB1RF_0LF1RB_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB1LF_0RF1LB_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_1LD1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1RE1RF_1LB0LA_1RD1RG_0RA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LA1RF_1LC1RE_1LG0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RF_1RA1LF_1RC1LE_1RG0LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LE1LC_1RB0RA_0LG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_1RE1RC_1LB0LA_0RG1LB_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LC_1LE0LG_0LB1LE_1RB1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RC_1RE0RG_0RB1RE_1LB1LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4848_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0RG_1LE0RG_1LA0LE_1LG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0LG_1RE0LG_1RA0RE_1RG---_1LD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4848_06 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LG_1LE0RC_1RD1LB_---1LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RG_1RE0LC_1LD1RB_---1RG_1LC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0RG_1RD0LF_---0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0LG_1LD0RF_---0LA_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0RG_1RD0LF_---0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0LG_1LD0RF_---0LA_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1RB0RF_1RD---_1RA0LE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1LB0LF_1LD---_1LA0RE_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_10 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_1RE0RC_1LF0LD_1RB1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_1LE0LC_1RF0RD_1LB1LF_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_1RE0RC_1RF0LD_1RB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_1LE0LC_1LF0RD_1LB1LA_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_12 : ~halts (TM_from_str "1RB0LC_1LB1RA_---1RD_0LE0RB_1LG1LF_1RC1LE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_---1LD_0RE0LB_1RG1RF_1LC1RE_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_13 : ~halts (TM_from_str "1RB0LC_1LB1RA_1RE1LD_1LA1LC_---0RF_1RG1RF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_1LE1RD_1RA1RC_---0LF_1LG1LF_1RC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_14 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LB_0RE0RC_0LF0RG_1RG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RB_0LE0LC_0RF0LG_1LG1RB_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_15 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LB_1RE0RC_1LA0RE_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RB_1LE0LC_1RA0LE_1RG1RC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RG1RE_0RF---_0LA0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LG1LE_0LF---_0RA0LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LC_1RA1LD_1RF0LD_1LB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RC_1LA1RD_1LF0RD_1RB1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4848_18 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LB1LF_0RA0RA_1RD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RB1RF_0LA0LA_1LD0RG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_1LE1RF_1RF1LG_1LF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_1RE1LF_1LF1RG_1RF0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4848_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA1LD_1RB1RE_1LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA1RD_1LB1LE_1RG0RB_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LB0RB_1LA1LG_1RD0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RB0LB_1RA1RG_1LD0LA_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_22 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RF0LD_1LE1LB_1LA1LE_---0RG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LF0RD_1RE1RB_1RA1RE_---0LG_1RB0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_0RG1RA_0LF0LE_1RF0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_0LG1LA_0RF0RE_1LF0LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4848_24 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_1LF1RE_0RB0RF_0RG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_1RF1LE_0LB0LF_0LG0RB_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
