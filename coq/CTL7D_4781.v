(* CTL7D_4781.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4781) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_00 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LC0RE_1RB1RF_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RD_0RC0LE_1LB1LF_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD1RG_1LE1RE_1LF0LF_0RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1LD1LG_1RE1LE_1RF0RF_0LA0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4781_02 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD1LF_1LE1RC_0LF---_0LG0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LG_1RD1RF_1RE1LC_0RF---_0RG0RD_1RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4781_03 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE1RB_1LF0LE_1RB1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE1LB_1RF0RE_1LB1RG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4781_04 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0RC_1LE1RB_1LF0LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0LC_1RE1LB_1RF0RE_0RG0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_05 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE0LD_1LC0LE_1LD0RF_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE0RD_1RC0RE_1RD0LF_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_06 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LD0LE_0LE1RG_1RF1LC_1RF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LD_1RD0RE_0RE1LG_1LF1RC_1LF0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4781_07 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD1RA_1LE0LF_1RE1LA_---0LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD1LA_1RE0RF_1LE1RA_---0RG_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD1RA_1LE1LG_1LF0LD_1RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD1LA_1RE1RG_1RF0RD_1LA1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4781_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LD1LB_0RE1RD_1LF1RD_0LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1RD1RB_0LE1LD_1RF1LD_0RG0RB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LF_1LA1LD_0LG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RF_1RA1RD_0RG1LB_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD1LB_1LA0LG_0LG0RF_0RA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD1RB_1RA0RG_0RG0LF_0LA1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0RD_0LE1LE_1RA1LF_1LE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0LD_0RE1RE_1LA1RF_1RE1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RC_1LA0LE_1LA0LD_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LC_1RA0RE_1RA0RD_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1LD_0LC0LF_1RB0RB_0LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1RD_0RC0RF_1LB0LB_0RG0RB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_15 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RG_0LE0LD_0LF0LA_1LA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LG_0RE0RD_0RF0RA_1RA1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4781_16 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RE0RD_1RE---_1LF0LB_1LG0LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1LE0LD_1LE---_1RF0RB_1RG0RF_1LB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_17 : ~halts (TM_from_str "1RB0RD_0RC0RD_0RD0LF_1LE1RA_1LC1LD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LD_0LD0RF_1RE1LA_1RC1RD_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_18 : ~halts (TM_from_str "1RB0RD_1LC0LA_1LD0LB_1RE---_1RF0LE_0RG0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_1RD0RB_1LE---_1LF0RE_0LG0RC_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_19 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_1RF0RA_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_1LF0LA_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_20 : ~halts (TM_from_str "1RB0RD_1LC1LC_0LD0LC_1LE0LB_1RF0LB_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_0RD0RC_1RE0RB_1LF0RB_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_21 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD0LB_1RE1LG_0RF0LE_0RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD0RB_1LE1RG_0LF0RE_0LA0LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_22 : ~halts (TM_from_str "1RB0RD_1LC1LG_0RB0RD_1RE1LD_---1RF_1LB1RC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0LB0LD_1LE1RD_---1LF_1RB1LC_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_23 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1LD_0RB0LF_1LA0LD_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1RD_0LB0RF_1RA0RD_1RB1RG_0RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4781_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0LF_1LD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0RF_1RD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
