(* CTL7D_4968.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4968) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_00 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RF1LD_1LE0RA_1RF1LF_1RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0LF1RD_1RE0LA_1LF1RF_1LG0RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_01 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RE1LD_0LB---_1LE0RA_0LG0RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1LE1RD_0RB---_1RE0LA_0RG0LF_0RC1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0RE1LG_1LA0LF_0LD0LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0LE1RG_1RA0RF_0RD0RF_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF1RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_0RD1LE_0LB0LG_1LA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RF0RD_0LD1RE_0RB0RG_1RA0RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4968_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_0LE0RE_1RG1LF_1LD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LD0RC_0RE0LE_1LG1RF_1RD1LF_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_---0LD_1LE0LD_1LA1LE_1RA1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_---0RD_1RE0RD_1RA1RE_1LA1LG_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD0LC_0LE---_1LA1LE_1RA1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD0RC_0RE---_1RA1RE_1LA1LG_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD0LC_1LE0RE_1LG1LF_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD0RC_1RE0LE_1RG1RF_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC0LD_1RB0RA_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC0RD_1LB0LA_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_11 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RG_1RE0LD_1LF1LB_0LA1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LG_1LE0RD_1RF1RB_0RA1RF_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_12 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1RA_1LE0LD_1RA1LF_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1LA_1RE0RD_1LA1RF_0RG0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_13 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1LE_---0LC_1LB1RA_1RG0LG_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1RE_---0RC_1RB1LA_1LG0RG_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_14 : ~halts (TM_from_str "1RB0RB_1RC1LD_1RD0RB_1RE---_1LF1RC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1LD0LB_1LE---_1RF1LC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_15 : ~halts (TM_from_str "1RB0RB_1RC1LE_0LD1RF_1LE1LD_1RA0LB_1RG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0RD1LF_1RE1RD_1LA0RB_1LG---_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_16 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD1LG_---1LA_0LF1LC_1LB1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD1RG_---1RA_0RF1RC_1RB1LG_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_17 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD1RE_1LB1RA_0LF1RF_---1RD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0LD1LE_1RB1LA_0RF1LF_---1LD_1RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_18 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LC_0RB0LE_0LC0LD_0RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RC_0LB0RE_0RC0RD_0LG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_19 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE0LB_1LF0LE_1RB0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE0RB_1RF0RE_1LB0RG_1LD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_20 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0RC_1LE1RB_1LF0LE_1LG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0LC_1RE1LB_1RF0RE_1RG0RC_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_21 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0RG_1LE1RB_1LF0LE_1RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0LG_1RE1LB_1RF0RE_1LB0RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_22 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RB_1LE0LB_1LF0LE_1LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD1LB_1RE0RB_1RF0RE_1RG0RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4968_23 : ~halts (TM_from_str "1RB0RC_0LA1RD_0RD1RA_0LE1LF_1LC---_1LG0LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LD_0LD1LA_0RE1RF_1RC---_1RG0RF_1LC1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4968_24 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD0RF_1RB1LE_1LA0LD_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD0LF_1LB1RE_1RA0RD_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
