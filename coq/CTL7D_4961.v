(* CTL7D_4961.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4961) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_00 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LG_0RC0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RG_0LC0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_01 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LG_0RC0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RG_0LC0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1LA_0RE1LC_1LB1RE_1LG1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_---1RA_0LE1RC_1RB1LE_1RG1RA_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RB1LD_0RE0LG_1LF1RE_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_0LB1RD_0LE0RG_1RF1LE_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_04 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LC_0RE1LF_0RA1RE_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RC_0LE1RF_0LA1LE_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_05 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LC_0RE1RF_0RA1RE_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RC_0LE1LF_0LA1LE_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_06 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LC_1LE0RC_1RF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RC_1RE0LC_1LF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_07 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LF0LD_1RE1LD_0RB1RE_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RF0RD_1LE1RD_0LB1LE_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0LA_1RE1RG_0LF1RC_1RA1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0RA_1LE1LG_0RF1LC_1LA1RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0LA_1RE1RG_0LF1RC_1RA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0RA_1LE1LG_0RF1LC_1LA1RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_10 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RA_1LE0LG_1LA0LB_1LC1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LA_1RE0RG_1RA0RB_1RC1RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE0LG_1RE1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_1RE0RG_1LE1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_0LE0LB_1RF1LC_1LA0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LG_0RE0RB_1LF1RC_1RA0LE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_13 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD1RA_1LE1RD_0LD1LF_1RB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD1LA_1RE1LD_0RD1RF_1LB1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LA_0LE1RG_1LA1LE_1LE1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD0RA_0RE1LG_1RA1RE_1RE1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_15 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LA_0LB1RG_1LA1LB_1LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RA_0RB1LG_1RA1RB_1RB1LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_16 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LA_1RE1RG_0LF1RC_1RA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RA_1LE1LG_0RF1LC_1LA1RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_17 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RD_1LE0LG_1LA0LD_---0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LD_1RE0RG_1RA0RD_---0LA_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_18 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC0LD_0RE0LG_1RB---_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC0RD_0LE0RG_1LB---_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4961_19 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC0LD_0RA1LE_0RE1LF_0LA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC0RD_0LA1RE_0LE1RF_0RA0LG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0LD_1RE0RB_0LA---_1LC1LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0RD_1LE0LB_0RA---_1RC1RF_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_21 : ~halts (TM_from_str "1RB0LF_1LB0RC_1LD1LC_1RE0LD_1LC1RF_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1RD1RC_1LE0RD_1RC1LF_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4961_22 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RE1LD_1LA1LC_1LG1RF_1RE0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LE1RD_1RA1RC_1RG1LF_1LE0LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_23 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LD0LC_0LE0LA_1RE1LB_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_0RD0RC_0RE0RA_1LE1RB_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4961_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_0RG1RC_---0LA_1LA1LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_0LG1LC_---0RA_1RA1RC_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
