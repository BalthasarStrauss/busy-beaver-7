(* CTL7D_5096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5096) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5096_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE1LG_1LF1RE_1RD0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE1RG_1RF1LE_1LD0RB_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_1LE0LG_0LB1LF_1LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA0RD_1RE0RG_0RB1RF_1RD0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LD_1LA1LF_1RF0RD_1LC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RD_1RA1RF_1LF0LD_1RC1LG_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1LE0LB_1RA0LF_---1LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD1RC_1RE0RB_1LA0RF_---1RG_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LE0RD_0RA1LB_1RA0LF_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RE0LD_0LA1RB_1LA0RF_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LG_0RD1RF_0RC---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RG_0LD1LF_0LC---_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_0LE0LA_1RF---_1RB1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD0RB_0RE0RA_1LF---_1LB1RF_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_08 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_1RA1RF_0RC0RG_---1RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RC_1LA1LF_0LC0LG_---1LG_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5096_09 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA0LD_0LB0RG_1RF0RG_1RD---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA0RD_0RB0LG_1LF0LG_1LD---_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_10 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LD1LB_1RE0LG_0RA1RF_---1RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_0RD1RB_1LE0RG_0LA1LF_---1LD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_11 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1LD_0LB1RB_---0RF_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1RD_0RB1LB_---0LF_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_12 : ~halts (TM_from_str "1RB1RE_1LC1LE_---1LD_1RE0LA_1LF0RA_1LD1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_---1RD_1LE0RA_1RF0LA_1RD1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_13 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD0LC_1RA0LG_1LB0LF_1LE0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD0RC_1LA0RG_1RB0RF_1RE0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_14 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD0LB_1RA1LC_1LD0LF_---0RD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD0RB_1LA1RC_1RD0RF_---0LD_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RE0LD_1LB0LC_1RA0RF_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LE0RD_1RB0RC_1LA0LF_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RE0LD_1LB0LC_1RA0RF_1RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LE0RD_1RB0RC_1LA0LF_1LE1LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_0LE0LC_1RC---_1LG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_0RE0RC_1LC---_1RG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_---1LD_1RA0LF_0RB1LC_1LG1LD_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_---1RD_1LA0RF_0LB1RC_1RG1RD_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_1RA0LC_0RB0LF_---1RB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_1LA0RC_0LB0RF_---1LB_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_0LB0LC_0RF1RG_---1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_0RB0RC_0LF1LG_---1LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG1RB_1LE1RA_1RF0LE_0RB---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RG1LB_1RE1LA_1LF0RE_0LB---_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5096_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA1RB_0RB1RA_---0LF_0RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA1LB_0LB1LA_---0RF_0LD0RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5096_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0RD_0RG1LE_1LF0RA_1LC0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0LD_0LG1RE_1RF0LA_1RC0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5096_24 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1RE0LA_0LF1RF_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1LE0RA_0RF1LF_1LE0LG_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
