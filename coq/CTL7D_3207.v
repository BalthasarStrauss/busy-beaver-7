(* CTL7D_3207.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RA_0LD0LE_1RF0LB_1LG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LA_0RD0RE_1LF0RB_1RG---_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_01 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RE_1RB1LE_1RF1LD_---0RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LE_1LB1RE_1LF1RD_---0LA_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE0RG_1RB0LF_1LE0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE0LG_1LB0RF_1RE0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_03 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1LF_1LE0LC_1RA0RF_1RE1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1RF_1RE0RC_1LA0LF_1LE1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_04 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LC0RD_---0LE_1LF1LD_1LA0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RC0LD_---0RE_1RF1RD_1RA0RF_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_05 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0RD_1RF0LE_1LD1LE_0RA0RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0LD_1LF0RE_1RD1RE_0LA0LG_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_06 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_1RF1LC_0LA0LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_1LF1RC_0RA0RG_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_07 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD0LD_1RE0RF_1LB1RG_1RB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LD0RD_1LE0LF_1RB1LG_1LB1LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF1LD_1LE1RB_0LC0LE_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF1RD_1RE1LB_0RC0RE_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_10 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_0LF0LE_0LF1LC_1LA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_0RF0RE_0RF1RC_1RA0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_1LB1RF_---1RD_0RD0RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_1RB1LF_---1LD_0LD0LA_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_12 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE0RD_---1RC_1RF0LB_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE0LD_---1LC_1LF0RB_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_0LE0LD_1LF1LE_1RA0RC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_0RE0RD_1RF1RE_1LA0LC_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_15 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LF_1LD1RE_0RF0LF_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1RF_1RD1LE_0LF0RF_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_16 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LC_1RE1LF_0LF0RA_1RB1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0RC_1LE1RF_0RF0LA_1LB1RD_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_17 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB0RF_1LE0RB_0LF---_1LG0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RB0LF_1RE0LB_0RF---_1RG0RE_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3207_18 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3207_19 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD1RA_0RC0LE_1RB0LF_0LD1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD1LA_0LC0RE_1LB0RF_0RD1RE_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
