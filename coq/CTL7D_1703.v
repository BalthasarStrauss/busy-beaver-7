(* CTL7D_1703.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1703) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_00 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RD1LA_0RG1LE_---0LF_1RD0LD_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_1LD1RA_0LG1RE_---0RF_1LD0RD_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_01 : ~halts (TM_from_str "1RB0RB_1LC1LG_1LD1RC_1LF0RE_1LG1RD_---0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_1RD1LC_1RF0LE_1RG1LD_---0RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE1LD_0LC0LE_1RB1LF_0RF0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE1RD_0RC0RE_1LB1RF_0LF0LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB0LE_1LF1RE_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB0RE_1RF1LE_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RC0LD_1RA1LD_1RA0LF_1LG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LC0RD_1LA1RD_1LA0RF_1RG1RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RE1RF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LE1LF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1RF_1RE0LD_1LB1LD_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1LF_1LE0RD_1RB1RD_1LG0LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_07 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_1RE1LF_1LB---_1LB1LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_1LE1RF_1RB---_1RB1RG_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_08 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LG_1LE1RF_1LA0LE_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RG_1RE1LF_1RA0RE_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1703_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RG_---0LE_0LA0LF_1LE1LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0LG_---0RE_0RA0RF_1RE1RG_1LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_10 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LF_0RE1RB_1LF---_1LC0LC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD0RF_0LE1LB_1RF---_1RC0RC_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_11 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0LF_1LE---_1LA1LG_0RA1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1RD0RF_1RE---_1RA1RG_0LA1RB_1RC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_12 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_1LC1RF_1LF0RA_1LG0RF_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_1RC1LF_1RF0LA_1RG0LF_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_13 : ~halts (TM_from_str "1RB0RC_0LC0LB_1LG1RD_1RE1RC_1RF0RG_1LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1RG1LD_1LE1LC_1LF0LG_1RB1RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_14 : ~halts (TM_from_str "1RB0RC_0LC0LG_0LF1RD_1LE0RA_1LB1LD_1RA---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0RF1LD_1RE0LA_1RB1RD_1LA---_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_15 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LC_---1RE_1RA0LF_1LA1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1RC_---1LE_1LA0RF_1RA1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_16 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RD0LD_1RE0LF_1LB0LA_0LG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LD0RD_1LE0RF_1RB0RA_0RG0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_17 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RD1LC_1RG1LE_---0LF_0RB0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_1LD1RC_1LG1RE_---0RF_0LB0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_18 : ~halts (TM_from_str "1RB0RC_0LC1RE_0LD1LC_1RA0LD_1RF1LG_0RA0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_0RD1RC_1LA0RD_1LF1RG_0LA0LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_19 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RG_1LE1RB_0LF0LD_0LG0LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LG_1RE1LB_0RF0RD_0RG0RE_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_20 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LF_1RE1LA_1LC0LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RF_1LE1RA_1RC0RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_21 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD0RF_1LE0RG_1LF0LD_1RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD0LF_1RE0LG_1RF0RD_1LA0RC_0RC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_22 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LD_0RE0LG_1LF0LB_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD0RD_0LE0RG_1RF0RB_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_23 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD1RB_1LE1LG_1LF0LD_0RC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD1LB_1RE1RG_1RF0RD_0LC1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1703_24 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LD1LC_1RE0LE_1RF1LG_1LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RD1RC_1LE0RE_1LF1RG_1RC1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
