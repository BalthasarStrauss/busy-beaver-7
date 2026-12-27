(* CTL7D_5869.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5869) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_00 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0LA1LF_0LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LD_0RA1RF_0RG1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_01 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LG_0LE1RC_---1LF_1RF1LB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RG_0RE1LC_---1RF_1LF1RB_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_0RD0RB_0RG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LA0LB_0LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RA0RB_0RG1RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_04 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_0RG0LF_0LA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RB1LD_1RE1LC_0LG0RF_0RA0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE0LG_1LF1LC_0RA---_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE0RG_1RF1RC_0LA---_0LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_0RA---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_0LA---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_07 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RD1LB_0RF1RE_1RG0LF_0LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0LD1RB_0LF1LE_1LG0RF_0RC0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD1RC_1LA1LE_1LG0LF_0RE0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD1LC_1RA1RE_1RG0RF_0LE0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LE0LD_0LE---_0LF0RA_1RC0LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RE0RD_0RE---_0RF0LA_1LC0RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_10 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_0LC1LE_0LF0LC_1RC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LA1RD_0RC1RE_0RF0RC_1LC0RG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RB1LD_1RA1LG_0RF0LG_1LF0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LB1RD_1LA1RG_0LF0RG_1RF0RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_12 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD0RE_1LG0LE_1LC0LF_1RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LB_1RD0LE_1RG0RE_1RC0RF_1LA0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_13 : ~halts (TM_from_str "1RB0RB_1RC0RF_1RD---_1LD1LE_0LE1RA_1LF0RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1LD---_1RD1RE_0RE1LA_1RF0LG_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_0RA1LE_0LF0LE_0RD1LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD---_0LA1RE_0RF0RE_0LD1RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_15 : ~halts (TM_from_str "1RB0RC_0LA1RF_0RD1LE_1LC1RD_0LC1LA_1RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LF_0LD1RE_1RC1LD_0RC1RA_1LG0LE_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_16 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RG_0LE---_1LG0LF_1LD1LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_1RD0LG_0RE---_1RG0RF_1RD1RE_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_17 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0LD_1LE0LG_1RA1RF_1RA1LD_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE0RD_1RE0RG_1LA1LF_1LA1RD_0LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_18 : ~halts (TM_from_str "1RB0RC_1LA0RC_---0RD_1LE1RD_1LF1LG_0RD0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_---0LD_1RE1LD_1RF1RG_0LD0RC_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_19 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LD1LC_1RA0LF_---0RA_1LG0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_0RD1RC_1LA0RF_---0LA_1RG0RG_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5869_20 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_1RC0LE_0LD1LF_0RG1LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_1LC0RE_0RD1RF_0LG1RG_0RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_21 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD1LC_0RA1RE_---1RF_1RA0LB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD1RC_0LA1LE_---1LF_1LA0RB_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_1LE1LF_1RA0RE_0LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RA0RD_1RE1RF_1LA0LE_0RG0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_23 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LA1RD_1RE1LD_---1RB_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RA1LD_1LE1RD_---1LB_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5869_24 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0RG_0LE1RC_1LF---_1LA0LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD0LG_0RE1LC_1RF---_1RA0RF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
