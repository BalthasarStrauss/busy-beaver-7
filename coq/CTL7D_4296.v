(* CTL7D_4296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LE0LD_0LC0LG_1RE0RF_1RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0RE0RD_0RC0RG_1LE0LF_1LA---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE1LD_1LA0LG_1RF1LE_---1RB_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LE1RD_1RA0RG_1LF1RE_---1LB_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LD_1LA0LB_0RF1RB_1RG---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RD_1RA0RB_0LF1LB_1LG---_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RF1LA_0RB0LE_1LD0LE_0LG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LF1RA_0LB0RE_1RD0RE_0RG1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1LA0LA_---1RF_0RG1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1RA0RA_---1LF_0LG1RF_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1LA0LA_---1RF_0RG1LG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1RA0RA_---1LF_0LG1RG_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1LA0LA_---1RF_0RG1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1RA0RA_---1LF_0LG1LG_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RA1LD_0LE0LA_0RF1RF_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LA1RD_0RE0RA_0LF1LF_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_08 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LC_1RE1LA_1RF0LD_0LG0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RC_1LE1RA_1LF0RD_0RG0LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_09 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LC_1RE1LA_1RF0LD_1RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RC_1LE1RA_1LF0RD_1LB0LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RB_1LE0LD_0RE0LF_1LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LB_1RE0RD_0LE0RF_1RA0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1LE_0LE---_0LF1LF_0LG0RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD1RE_0RE---_0RF1RF_0RG0LE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4296_12 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RB0RD_1RE0RG_1LF0LB_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_1LB0LD_1LE0LG_1RF0RB_1RA0RF_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_13 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_1RE0LF_1RC1RG_1RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RA0LD_1LE0RF_1LC1LG_1LG1RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RA1LC_1RE1LD_---0RF_1RA0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LA1RC_1LE1RD_---0LF_1LA0RA_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_15 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1LE1LD_0LF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1RE1RD_0RF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_16 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE0LG_0LA1LF_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE0RG_0RA1RF_1RA0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_17 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1LG_0LA1LF_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1RG_0RA1RF_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_18 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LC_1RC0RD_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RC_1LC0LD_1LE0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_19 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RC_1LE1LA_0LA1RC_0LB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LC_1RE1RA_0RA1LC_0RB0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_20 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RA_1LE0LE_0LA1LF_0LB---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LA_1RE0RE_0RA1RF_0RB---_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_21 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD1RF_1LE1LE_0LA0LE_1RG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD1LF_1RE1RE_0RA0RE_1LG1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_22 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD1RG_0RE1LA_0LA1RF_0LD---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD1LG_0LE1RA_0RA1LF_0RD---_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_23 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD0RA_1LE0RC_0LA1LF_1LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1LD0LA_1RE0LC_0RA1RF_1RD0RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4296_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC1LD_0RA1LG_1RB0LF_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RC1RD_0LA1RG_1LB0RF_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
