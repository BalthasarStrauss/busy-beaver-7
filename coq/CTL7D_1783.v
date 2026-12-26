(* CTL7D_1783.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1783) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_0RE1LG_0RB0RC_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_0LE1RG_0LB0LC_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_0RE1LG_0RB0RG_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_0LE1RG_0LB0LG_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE---_1RA0RF_0LF0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD1RB_0LE---_1LA0LF_0RF0LG_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LD_1RE0LD_0RB0LF_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD1RD_1LE0RD_0LB0RF_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_04 : ~halts (TM_from_str "1RB1RF_0LC1LC_1RD0LB_0RE1LC_1RA0RC_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RC_1LD0RB_0LE1RC_1LA0LC_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_05 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RE0RD_1RC0LE_1LD0LF_1LE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1LE0LD_1LC0RE_1RD0RF_1RE0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_06 : ~halts (TM_from_str "1RB1RF_0LC1LE_---1LD_1RB0LG_0LA0RF_1RD1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_---1RD_1LB0RG_0RA0LF_1LD1LG_1LE0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_07 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA0RD_0LE0RE_1LB1RC_1LG1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA0LD_0RE0LE_1RB1LC_1RG1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_08 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_0RE0LB_1LD1RA_0RG---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_0LE0RB_1RD1LA_0LG---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_09 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_0RE0LB_1LD1RA_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_0LE0RB_1RD1LA_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_10 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_1LE0LG_1RA0LB_1LB1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_1RE0RG_1LA0RB_1RB1LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_11 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RD0LB_1RA---_1RA1LB_1RD0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LD0RB_1LA---_1LA1RB_1LD0LG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_12 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RE1LD_0RE0LB_1LD1RA_0RG---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LE1RD_0LE0RB_1RD1LA_0LG---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_13 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RE1LD_0RE0LB_1LD1RA_0RG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LE1RD_0LE0RB_1RD1LA_0LG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_14 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RE1LD_0RE0LB_1LD1RA_0RG---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LE1RD_0LE0RB_1RD1LA_0LG---_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_15 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF1LD_0RE0LB_1LD1RA_0RG---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF1RD_0LE0RB_1RD1LA_0LG---_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1783_16 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF1RD_1LB1LA_1RA0LD_1RG0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF1LD_1RB1RA_1LA0RD_1LG0LE_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_17 : ~halts (TM_from_str "1RB1RF_0LC1LE_1LE0RD_1LB1RE_1RA0LB_1LG1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1RE0LD_1RB1LE_1LA0RB_1RG1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1783_18 : ~halts (TM_from_str "1RB1RF_0LC1LE_1LF1RD_1LB1LA_1RA0LD_1RG0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1RF1LD_1RB1RA_1LA0RD_1LG0LE_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_19 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD1LB_0RD0RE_1RA1LC_1RG1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1LD1RB_0LD0LE_1LA1RC_1LG1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_20 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD1LD_1RE0LA_1LB1RC_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1LD1RD_1LE0RA_1RB1LC_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_21 : ~halts (TM_from_str "1RB1RF_0LC1LF_---1LD_1LE0LE_1LA0LB_0RA0LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_---1RD_1RE0RE_1RA0RB_0LA0RG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_22 : ~halts (TM_from_str "1RB1RF_0LC1LF_---1LD_1LE0RD_1LA0LB_0RA0LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_---1RD_1RE0LD_1RA0RB_0LA0RG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_23 : ~halts (TM_from_str "1RB1RF_0LC1LF_---1LD_1LE1LG_1LA0LB_0RA0LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_---1RD_1RE1RG_1RA0RB_0LA0RG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1783_24 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LD1LB_1RE0LG_1RE1RA_1LB0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RD1RB_1LE0RG_1LE1LA_1RB0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
