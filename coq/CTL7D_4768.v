(* CTL7D_4768.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RA_1LE0LD_1LA1LE_1RG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LA_1RE0RD_1RA1RE_1LG1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_01 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0RE_0LF1LE_1RE0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0LE_0RF1RE_1LE0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_02 : ~halts (TM_from_str "1RB1RD_0LC1LF_1LD1LB_1RE1LC_---1RA_1LD1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_1RD1RB_1LE1RC_---1LA_1RD1LG_1RA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4768_03 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD---_1LE0RD_0LE1LA_0RG1LE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD---_1RE0LD_0RE1RA_0LG1RE_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_04 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD1LC_0RE1LB_---1RF_0RB1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1LD1RC_0LE1RB_---1LF_0LB1LG_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_05 : ~halts (TM_from_str "1RB1RD_1LC0LA_---1LD_0RE1LG_1RG0LF_1LE0LB_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_---1RD_0LE1RG_1LG0RF_1RE0RB_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RD0LB_1RF0RE_1LF---_1LG0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0LD0RB_1LF0LE_1RF---_1RG0LA_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4768_07 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LF0RD_1RA0LE_0RC---_0LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RF0LD_1LA0RE_0LC---_0RG0RF_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4768_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LB0LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_0RB0RG_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD0RD_1LE0RB_1RC1LF_---1LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD0LD_1RE0LB_1LC1RF_---1RG_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RA_1RE0LD_1LF1RG_1LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD1LA_1LE0RD_1RF1LG_1RD0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_11 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA1LG_0RE1LD_---0LF_1LC0RF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA1RG_0LE1RD_---0RF_1RC0LF_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_12 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LE1LD_1LE0LD_1RA0LF_0RB1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RE1RD_1RE0RD_1LA0RF_0LB1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LG1LD_1RA1RF_0RF---_1LB1RG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RG1RD_1LA1LF_0LF---_1RB1LG_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0LG_1LA0LD_---1RF_1LG0LB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0RG_1RA0RD_---1LF_1RG0RB_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_15 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RF1RD_1LC1LE_1LB0RD_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0LF1LD_1RC1RE_1RB0LD_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4768_16 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA0LB_1LF0RE_1RA1RC_---0LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA0RB_1RF0LE_1LA1LC_---0RG_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_17 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RC_1RG0RF_0RB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LC_1LG0LF_0LB1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_18 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RB1LD_1LE1LC_1RA1RF_0LD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LB1RD_1RE1RC_1LA1LF_0RD0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_---0LD_1RE1LF_1RA0RA_1LG1LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---0RD_1LE1RF_1LA0LA_1RG1RB_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1RA1RF_---0RB_1RD0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_1LA1LF_---0LB_1LD0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_21 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0LE0RF_1LF---_0LG0RD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_0RE0LF_1RF---_0RG0LD_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4768_22 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RB_1LE0LF_0RA0LD_0LE0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1LB_1RE0RF_0LA0RD_0RE0LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4768_23 : ~halts (TM_from_str "1RB1RF_0LC1LB_---1LD_1LE0RA_1RD0LB_0RG1RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_---1RD_1RE0LA_1LD0RB_0LG1LA_0RE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4768_24 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD0RC_1LE1LB_1LF0LE_1RA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1LD0LC_1RE1RB_1RF0RE_1LA0RC_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
