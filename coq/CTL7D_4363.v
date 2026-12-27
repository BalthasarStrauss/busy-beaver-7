(* CTL7D_4363.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4363) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4363_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LB0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_0RB0RG_0RB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4363_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA---_1LF0RD_0LG0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA---_1RF0LD_0RG0RF_0LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4363_02 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA1RC_1LF0RD_---0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LC_1RF0LD_---0RG_1RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LA1RA_1LE---_1LF0LF_1RG0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RA1LA_1RE---_1RF0RF_1LG0RE_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LD0LB_1RD0RE_1RG1RA_1RB1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RD0RB_1LD0LE_1LG1LA_1LB1RB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_05 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA1LD_0RE1LF_1LA1RE_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA1RD_0LE1RF_1RA1LE_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_06 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LC_1RE0LD_1RF0RG_1RA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RC_1LE0RD_1LF0LG_1LA0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_07 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LD_0RE0LC_1RG0LF_0LE1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RD_0LE0RC_1LG0RF_0RE1LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_1RG0LB_1RB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_1LG0RB_1LB0LA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD1RA_1RE0LD_1LF1RG_1LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RD1LA_1LE0RD_1RF1LG_1RD0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RF_1LE---_1LG0LF_0RA0RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0LF_1RE---_1RG0RF_0LA0LE_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_11 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RF_1LE---_1RG0LF_0RA0RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0LF_1RE---_1LG0RF_0LA0LE_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LF_1RE0RG_1LF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0RF_1LE0LG_1RF1LA_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_13 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0LC0RG_1LF0RE_0LF0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0RC0LG_1RF0LE_0RF0RA_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_14 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0RG_1LE1LE_0LF0LE_0RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0LG_1RE1RE_0RF0RE_0LA0RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4363_15 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD---_0LA1RD_1LF0RE_0LF1LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD---_0RA1LD_1RF0LE_0RF1RA_0LD0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4363_16 : ~halts (TM_from_str "1RB1RE_1LC---_0RE1LD_1LC0LG_0RF0LC_0RA1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LE1RD_1RC0RG_0LF0RC_0LA1LF_1RE1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_17 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LB_1RA---_1RF0RF_1LG0RA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RD0RB_1LA---_1LF0LF_1RG0LA_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4363_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RD0RA_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_0LD0LA_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4363_19 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_---1RE_1RA1RC_1LG0RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_---1LE_1LA1LC_1RG0LE_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_20 : ~halts (TM_from_str "1RB1RE_1LC1LE_---1LD_1RE0RB_1LF0RA_1LD1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_---1RD_1LE0LB_1RF0LA_1RD1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_21 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA1LD_1LC0LC_0RG0LF_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RA1RD_1RC0RC_0LG0RF_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_---1LD_1RA0LF_0RB0LB_1LG1LD_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_---1RD_1LA0RF_0LB0RB_1RG1RD_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_23 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_1LE1RF_1LC0LE_0RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD0RC_1RE1LF_1RC0RE_0LB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4363_24 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1LE0LD_1LF1LD_1RB1LA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_0LD---_1RE0RD_1RF1RD_1LB1RA_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
