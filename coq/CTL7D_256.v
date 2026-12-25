(* CTL7D_256.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 256) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE1LD_1LC0RF_1RC1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_1RE1RD_1RC0LF_1LC1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1RF_1LE0RF_1LC1LD_0RC0LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1LF_1RE0LF_1RC1RD_0LC0RG_0RC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_02 : ~halts (TM_from_str "1RB0LC_1LA0LB_1RD0LA_0RE0RB_0RF1RD_1LF1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RB_1LD0RA_0LE0LB_0LF1LD_1RF1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB1LC_---0LE_1RF1LF_1RF0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB1RC_---0RE_1LF1RF_1LF0LG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LF1RE_0RF0LF_1LB0RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RF1LE_0LF0RF_1RB0LG_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RF_1LC0LE_1RD---_1RC1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LF_1RC0RE_1LD---_1LC1LG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RF_1LC1LE_0RF---_1RC1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LF_1RC1RE_0LF---_1LC1LG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_1LC1LE_1LF---_0RC0LC_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LG_1RC1RE_1RF---_0LC0RC_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_1LC1RE_0RF0LC_---0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LG_1RC1LE_0LF0RC_---0LG_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_1LC1RE_0RF0LF_---0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LG_1RC1LE_0LF0RF_---0LG_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RA1LF_1RD0RE_0LA1RE_0RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LA1RF_1LD0LE_0RA1LE_0LB1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD0LA_0RE0RG_1RE1RF_1RB---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD0RA_0LE0LG_1LE1LF_1LB---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_12 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD0RE_1LA0LG_1RC1RF_0RC0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD0LE_1RA0RG_1LC1LF_0LC0RC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_13 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LA_0RE1RB_1RE0RF_1LC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD0RA_0LE1LB_1LE0LF_1RC1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_14 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LF_0RE0RG_0RB1RC_1LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD0RF_0LE0LG_0LB1LC_1RC0RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_15 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LC_0RE0RA_0RG1RA_---0LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD1RC_0LE0LA_0LG1LA_---0RG_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_256_16 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD1LA_0RE1RA_1RF1RD_0RB0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD1RA_0LE1LA_1LF1LD_0LB0LC_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_17 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0LA_0RE0RB_1RE1RF_1RB---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD0RA_0LE0LB_1LE1LF_1LB---_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_18 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0LA_0RE0RB_1RF1RD_1LC---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD0RA_0LE0LB_1LF1LD_1RC---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_19 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0RB_0RE0RB_1RF1RD_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD0LB_0LE0LB_1LF1LD_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_20 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RD_1RE0LF_0RF0RC_1LC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD0LD_1LE0RF_0LF0LC_1RC0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_21 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD1LF_1RE---_1RF1RB_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD1RF_1LE---_1LF1LB_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_22 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RE_1LA0LF_1RC0RG_1LC---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LE_1RA0RF_1LC0LG_1RC---_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_23 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RE_1LA0LF_1RC1RG_1LC---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LE_1RA0RF_1LC1LG_1RC---_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_256_24 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LD_1RE1LG_1LF0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RD_1LE1RG_1RF0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
