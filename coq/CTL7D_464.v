(* CTL7D_464.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 464) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_464_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RG_1LA1RB_1LB0LA_---0LD_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LG_1RA1LB_1RB0RA_---0RD_1LE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_464_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RG_1LA1RB_1LB0LA_---0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LG_1RA1LB_1RB0RA_---0RD_1LE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1RE_0RA1LC_1LA0RC_0LD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1LE_0LA1RC_1RA0LC_0RD1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1RG_0RA0LE_1RD0LB_0RB---_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1LG_0LA0RE_1LD0RB_0LB---_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_0LC1RD_1RE0RG_0RF0RA_1LA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0RC1LD_1LE0LG_0LF0LA_1RA0RB_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_05 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD---_1RE0RG_1LB1LD_0LB0RA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD---_1LE0LG_1RB1RD_0RB0LA_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_06 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0RE_1RE---_1LB1RG_1RA1LB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0LE_1LE---_1RB1LG_1LA1RB_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0RG_1LE0RF_1LB---_0RD1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0LG_1RE0LF_1RB---_0LD1RG_1RE0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_08 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0RG_1LE0RF_1LB---_0RG1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0LG_1RE0LF_1RB---_0LG1RG_1RE0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_09 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RA_0RC1LE_0LG1LC_0RE0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LA_0LC1RE_0RG1RC_0LE0LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_10 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RG_1RE1RC_1LA0RD_0LA0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LG_1LE1LC_1RA0LD_0RA0RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_11 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1RE_0LE0RB_1RG0LA_1RD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD1LE_0RE0LB_1LG0RA_1LD1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0LB_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0RB_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_14 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD---_1LA0RE_1LE1LF_1LD0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD---_1RA0LE_1RE1RF_1RD0RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_15 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_0LF1LC_1LB---_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_0RF1RC_1RB---_0LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_16 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_1LA1LC_1LB---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_1RA1RC_1RB---_1RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_17 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0LB_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0RB_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_18 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RA_1LE1RE_0RC1RA_0LD1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LA_1RE1LE_0LC1LA_0RD1RF_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_19 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_20 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RE_1LE---_0RA0LA_1RA0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LE_1RE---_0LA0RA_1LA0RB_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_21 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RG_0RE1RG_1RF---_1LB1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LG_0LE1LG_1LF---_1RB1RG_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_22 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD1LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1RE0RE_1LA1RE_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1LE0LE_1RA1LE_0RA0RC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_464_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_---1LE_1RB1LE_0LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_---1RE_1LB1RE_0RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
