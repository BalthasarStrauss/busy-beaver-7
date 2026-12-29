(* CTL7D_6146.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6146) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LF_0LA1LD_1LB0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RF_0RA1RD_1RB0RE_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RF_1LC0LA_0RB1RG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LF_1RC0RA_0LB1LG_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RE_1LD0LA_1RB0RB_1LF0LG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LE_1RD0RA_1LB0LB_1RF0RG_0RE1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_03 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RF_1RE1LG_1RA0LC_1RB1RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0LF_1LE1RG_1LA0RC_1LB1LC_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RF0RE_0RF1RE_0RG0LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LF0LE_0LF1LE_0LG0RG_0RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_05 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC1LB_1LF0RG_0LB0LA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC1RB_1RF0LG_0RB0RA_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_06 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RC_1RE0LF_0RF1LC_1LF0LB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LC_1LE0RF_0LF1RC_1RF0RB_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_07 : ~halts (TM_from_str "1RB---_1RC0RD_0LB0LF_1RE0LG_0RF1RB_1LG0RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RB0RF_1LE0RG_0LF1LB_1RG0LA_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_08 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LF_1LB0RG_0LA0RF_1LF0LB_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RF_1RB0LG_0RA0LF_1RF0RB_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD---_1LD0LE_0LE1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD---_1RD0RE_0RE1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LF_0RE1LD_0LF0RA_1LG0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RF_0LE1RD_0RF0LA_1RG0RE_0RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_11 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD---_1LE1RF_0LB1LE_0RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD---_1RE1LF_0RB1RE_0LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_12 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LA_0LE1LD_0RF0LE_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LF_0RD1RA_0RE1RD_0LF0RE_0LG---_1LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_13 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_1LE1LF_---0RD_1LA1RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_1RE1RF_---0LD_1RA1LG_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_15 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LA1LD_1RE0RD_0RA0LF_---1LC_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RA1RD_1LE0LD_0LA0RF_---1RC_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_16 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RB_0RF1LC_1LA0LB_---1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LB_0LF1RC_1RA0RB_---1LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_17 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD1LA_0RE0LB_0RF0RE_1RA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1LD1RA_0LE0RB_0LF0LE_1LA0LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_18 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RF1LD_1LE0LF_1RB0LC_0LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LF1RD_1RE0RF_1LB0RC_0RG0LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_19 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RD_1LB1LG_1LA0RF_1RE0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LD_1RB1RG_1RA0LF_1LE0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_20 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_0LD1RB_1RF0RG_1LG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LE_0RD1LB_1LF0LG_1RG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_21 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0LE_0RA0LB_1RC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LF_0RA0RE_0LA0RB_1LC1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_22 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_1LD1LE_0LB0RC_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_1RD1RE_0RB0LC_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6146_23 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1LF_1LA0RB_0LE1RC_1LG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1RF_1RA0LB_0RE1LC_1RG---_0LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6146_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RE0LD_0RC0LC_1RA0LF_1RG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LE0RD_0LC0RC_1LA0RF_1LG1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
