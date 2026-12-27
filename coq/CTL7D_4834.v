(* CTL7D_4834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_00 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_01 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LF_0LF0RA_0LG0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RF_0RF0LA_0RG0LB_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_02 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_0LF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_0RF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4834_03 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RA0RD_1LE0RC_0LF0LE_1LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1LA0LD_1RE0LC_0RF0RE_1RG0RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0LB_1LE1LC_1LA0LF_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1RD0RB_1RE1RC_1RA0RF_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_05 : ~halts (TM_from_str "1RB1RC_1LA0LA_1LD1LC_1RE0LB_---1RF_1RC0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1RD1RC_1LE0RB_---1LF_1LC0LG_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_06 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RA1RD_0LE0LG_1LC1LF_1RB1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1LA1LD_0RE0RG_1RC1RF_1LB1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_07 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LF0LD_0LG0RE_1LC1RD_1LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1RF0RD_0RG0LE_1RC1LD_1RA0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_08 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD1RG_1RE1RD_1LF0LF_1RC1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1LA_0LD1LG_1LE1LD_1RF0RF_1LC1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_09 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1LE0LC_1LF1LE_0RD1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1RE0RC_1RF1RE_0LD1RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_10 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LD1LB_1RE0LB_---0RF_0RG1RF_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1RD1RB_1LE0RB_---0LF_0LG1LF_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4834_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA0LB_1LE0RC_---0LF_1LG0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA0RB_1RE0LC_---0RF_1RG0RE_1RA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_12 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RC0RG_0LB1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_1LA1LE_0LC0LG_0RB1RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA0LD_1LE1LE_1RA0LF_0LB---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LA0RD_1RE1RE_1LA0RF_0RB---_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RF0LD_0LE1RD_0RB1LB_---1RA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LF0RD_0RE1LD_0LB1RB_---1LA_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_15 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0LE1LF_0LB0LD_1LB1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0RE1RF_0RB0RD_1RB1RD_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_16 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LG0RB_1LE0LC_1LF---_1RA0RC_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RG0LB_1RE0RC_1RF---_1LA0LC_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_17 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_0LE1LE_1RF0LD_1RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD1LA_0RE1RE_1LF0RD_1LG0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_18 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_0LE1LE_1RF0LD_1RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD1LA_0RE1RE_1LF0RD_1LG0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_19 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA0LF_1RC0RG_0LE1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0RD_1RA0RF_1LC0LG_0RE1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_20 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD1LB_1LE0RA_0LF0LA_1LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RD1RB_1RE0LA_0RF0RA_1RG0RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4834_21 : ~halts (TM_from_str "1RB1RC_1LC1LD_0LF0LD_1RE1LB_1RA0RG_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0RF0RD_1LE1RB_1LA0LG_1LD0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_22 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RD0LC_0RE0RB_0LE1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LD0RC_0LE0LB_0RE1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_23 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG0LD_0LE0LC_1LF---_0LB0LF_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG0RD_0RE0RC_1RF---_0RB0RF_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4834_24 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD1RA_1LE0RE_1LB---_1LB1LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_0LD1LA_1RE0LE_1RB---_1RB1RG_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
