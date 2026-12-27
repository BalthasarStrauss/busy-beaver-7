(* CTL7D_5397.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5397) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_00 : ~halts (TM_from_str "1RB0RG_1LC1LC_1LE0LD_0RB1LD_0RF0LD_0RA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1RE0RD_0LB1RD_0LF0RD_0LA1LF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_01 : ~halts (TM_from_str "1RB0RG_1LC1LC_1LE1RD_1LB0LC_0RF0LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1RE1LD_1RB0RC_0LF0RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RF0LD_0RE1LD_1LB0LD_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0LF0RD_0LE1RD_1RB0RD_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_0LB0RE_1RF1RA_0RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_0RB0LE_1LF1LA_0LA0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_0RA1RC_0LD0LF_1RD0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_0LA1LC_0RD0RF_1LD0LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0RA0LE_1RD0RB_0LD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0LA0RE_1LD0LB_0RD0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_06 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1LF1LE_---0LF_1RA1LC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1RF1RE_---0RF_1LA1RC_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_07 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA1RF_1RC1LE_1RC1LB_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RA1LF_1LC1RE_1LC1RB_0LG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_08 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA1RF_1RC1LE_1RC1LB_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RA1LF_1LC1RE_1LC1RB_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_09 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE1LC_0RF1RD_0LC---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE1RC_0LF1LD_0RC---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_10 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LE1LA_1RC1LD_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LF_1RE1RA_1LC1RD_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_11 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD1LC_0RF0RE_0LC1LA_1RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD1RC_0LF0LE_0RC1RA_1LG0LA_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_12 : ~halts (TM_from_str "1RB1LB_0RC0LC_1LD0LE_1LB1LG_1RF0LF_0RA---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_1RD0RE_1RB1RG_1LF0RF_0LA---_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5397_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1RC_0RE0RB_0LF0RC_0LA---_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD1LC_0LE0LB_0RF0LC_0RA---_0RG1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5397_14 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LD_0RE0LA_1RF---_0LD0RB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RD_0LE0RA_1LF---_0RD0LB_0LF1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5397_15 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_0RE1RF_1LA0RD_0RG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_0LE1LF_1RA0LD_0LG0LC_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5397_16 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RA_1LE---_1LF1RE_1LB1LF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD0LA_1RE---_1RF1LE_1RB1RF_0RB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_17 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD1RE_1LE1RC_1RA0LG_---1RD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_0LD1LE_1RE1LC_1LA0RG_---1LD_0RE1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LE_1LE1RF_0LA1LA_---1RG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RE_1RE1LF_0RA1RA_---1LG_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_19 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LD_1RB1LA_1LC1RF_---1RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RD1RD_1LB1RA_1RC1LF_---1LG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_20 : ~halts (TM_from_str "1RB1LC_0RC0RG_0RD0LE_1LD1RE_1RA1LF_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0LD0RE_1RD1LE_1LA1RF_---1RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_21 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---1RE_1RB0RF_1RE1RB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---1LE_1LB0LF_1LE1LB_0LC0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_22 : ~halts (TM_from_str "1RB1LC_1LC0LA_0RD1LB_1RG0RE_1LF1RD_0LC0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0LD1RB_1LG0LE_1RF1LD_0RC0RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_23 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_---0RB_1RF0RG_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_---0LB_1LF0LG_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5397_24 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0LC1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0RC1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
