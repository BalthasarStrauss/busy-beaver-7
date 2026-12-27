(* CTL7D_4892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1LE0RA_1LC0LE_1LE1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0RD_1RE0LA_1RC0RE_1RE1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_0LE0LB_0RF0RC_1RA0RE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD1RB_0RE0RB_0LF0LC_1LA0LE_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_0LE0LB_0RF0RC_1RA0RE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD1RB_0RE0RB_0LF0LC_1LA0LE_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LE1RD_1RG1RC_1LF0LF_1RB0LE_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE1LD_1LG1LC_1RF0RF_1LB0RE_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0RF_1RF0LC_1RG0RE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0LF_1LF0RC_1LG0LE_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1LG1RE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1RG1LE_1LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LE_1LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RG0LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LG0RG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LD_1LF0RF_1LA1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RD_1RF0LF_1RA1RG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0LE0RF_1RG1LB_1LE0RA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_0RE0LF_1LG1RB_1RE0LA_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_0RB0RA_1LF1RC_1LG1LA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_0LB0LA_1RF1LC_1RG1RA_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE1LC_1LA0LD_1RG0RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0RE1RC_1RA0RD_1LG0LG_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_1RE0LC_0LB0RD_1RG0LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_1LE0RC_0RB0LD_1LG0RF_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LC0LG_1RF0LG_1RG1RD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RC0RG_1LF0RG_1LG1LD_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0RA_1LC0LE_1LB1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0LA_1RC0RE_1RB1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1LE0LB_1LA0RD_0LD1RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF1RD_1RE0RB_1RA0LD_0RD1LG_1LB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1LE0LG_1LA0RD_1RB1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF1RD_1RE0RG_1RA0LD_1LB1LF_1RC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0RA_1LF0LE_0LC1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LA0RD_1RE0LA_1RF0RE_0RC1LE_1RB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_19 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0LD1RE_0RF0RC_1RG0LC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_0RD1LE_0LF0LC_1LG0RC_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_20 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RE1RE_0RF0RC_1RG0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_1LE1LE_0LF0LC_1LG0RD_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0RD_1RA1LC_0RF1RC_1LF1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0LD_1LA1RC_0LF1LC_1RF1LG_1RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_22 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0RD_1RF0LB_1RF1RC_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0LD_1LF0RB_1LF1LC_1RG0LA_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4892_23 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0RD_1RA1RE_1LF0LB_0LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0LD_1LA1LE_1RF0RB_0RG0RF_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4892_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_0RG1RC_0LF0LC_1RA1LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0LD_0LG1LC_0RF0RC_1LA1RA_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
