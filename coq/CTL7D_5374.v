(* CTL7D_5374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0LE0LC_1LF1RE_1LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_0RE0RC_1RF1LE_1RG0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_1RF1RE_---0RC_1LG0RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_1LF1LE_---0LC_1RG0LD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD1RB_0RF1RE_1RD---_1LF1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0RD1LB_0LF1LE_1LD---_1RF1RA_0RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_04 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RA_1RE0LC_1LF---_0LD1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD1LA_1LE0RC_1RF---_0RD1RG_1RC1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5374_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD0RG_0LE0RF_---0LF_0LA1LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1LD0LG_0RE0LF_---0RF_0RA1RF_1LA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5374_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1RC---_1RG0LF_1LG1LA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0RE0RD_1LC---_1LG0RF_1RG1RA_1RB0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_07 : ~halts (TM_from_str "1RB0RB_0LC1RC_1RD1RC_1LE1RA_1LG1LF_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_1LD1LC_1RE1LA_1RG1RF_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_08 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD---_1LE1RA_1RE1LF_1RD0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_0LD---_1RE1LA_1LE1RF_1LD0RG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0RG_1LE0LE_1RF1LC_1RC0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0LG_1RE0RE_1LF1RC_1LC0RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_10 : ~halts (TM_from_str "1RB0RB_1LC0LC_1LE0RD_---1RE_1LF1RG_1RA0LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1RE0LD_---1LE_1RF1LG_1LA0RB_0LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_11 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LA1RD_1RG1RE_1RC1LB_0RB1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RA1LD_1LG1LE_1LC1RB_0LB1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_12 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LF_0LF0LA_0LB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RF_0RF0RA_0RB0RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_13 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1RE0LG_0LF0LA_0LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1LE0RG_0RF0RA_0RB1RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_14 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1RE0LG_0LF0LA_0LB1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1LE0RG_0RF0RA_0RB1RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_15 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_16 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_0RC1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_0LC1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_17 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_1LE1LC_0RC1LG_0RC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_1RE1RC_0LC1RG_0LC1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_18 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD0RB_1RE1LB_1LF0RA_1LC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_0LD0LB_1LE1RB_1RF0LA_1RC1RE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_19 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA---_1LE1RA_0LF1LG_1RD0LB_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA---_1RE1LA_0RF1RG_1LD0RB_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_20 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA---_1LE1RA_1RE1LF_1RD0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA---_1RE1LA_1LE1RF_1LD0RG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5374_21 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD0LF_1LE0RB_1RC0LD_1LG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LC_1LD0RF_1RE0LB_1LC0RD_1RG1RA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_22 : ~halts (TM_from_str "1RB0RC_0LC0LC_---0RD_1LE0LE_1LF1LE_0RG1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RC_---0LD_1RE0RE_1RF1RE_0LG1RD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_23 : ~halts (TM_from_str "1RB0RC_0LC0LF_---1RD_1LE1RA_1LG1LF_1RG0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RF_---1LD_1RE1LA_1RG1RF_1LG0RD_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5374_24 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LE0LE_1LF1LE_0RG1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RE0RE_1RF1RE_0LG1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
