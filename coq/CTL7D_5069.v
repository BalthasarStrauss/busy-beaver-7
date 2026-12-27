(* CTL7D_5069.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5069) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA1LD_1RA1RF_1LG1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA1RD_1LA1LF_1RG1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA1LD_1RA1RF_1LG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA1RD_1LA1LF_1RG1LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA1LD_1RG1RF_1LA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA1RD_1LG1LF_1RA1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RG_1RE1LE_1LA1RC_1LD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD1LG_1LE1RE_1RA1LC_1RD1LF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD1LF_1RE1LD_---1RF_1RG0LC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD1RF_1LE1RD_---1LF_1LG0RC_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_05 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0LE_1LC1RA_1RF0LC_0RB---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0RE_1RC1LA_1LF0RC_0LB---_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_06 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD1RG_1RC1LE_1LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD1LG_1LC1RE_1RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LB_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RB_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5069_08 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0LD_0LE1RF_1LF1RE_0RA1LC_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE0RD_0RE1LF_1RF1LE_0LA1RC_1RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1LD_1LE1LA_0LC0RC_---1RC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_0LA1RD_1RE1RA_0RC0LC_---1LC_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1LC_0LE0LG_1RA0LG_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RD1RC_0RE0RG_1LA0RG_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_11 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RE1LD_0LC0RE_1RF1RF_0LC1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1LE1RD_0RC0LE_1LF1LF_0RC1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_12 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE0RE_1LF0LE_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE0LE_1RF0RE_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_13 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE0RE_1LF0LG_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE0LE_1RF0RG_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_14 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE0RG_1LF0LE_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE0LG_1RF0RE_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_15 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE0RG_1LF0LG_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE0LG_1RF0RG_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_16 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE1RF_1LF0LE_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE1LF_1RF0RE_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_17 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RA_1LE1RF_1LF0LG_0LA0RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LA_1RE1LF_1RF0RG_0RA0LE_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_18 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_1RE1LG_0LC0RG_1RA0LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RF_1LE1RG_0RC0LG_1LA0RD_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_19 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LA_0LF1LE_0LD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RA_0RF1RE_0RD1LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5069_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RE_1RE---_1RF1LE_0RA0LB_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LE_1LE---_1LF1RE_0LA0RB_1LD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_21 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_0LE1LE_1LF0LD_1RA0RD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_0RE1RE_1RF0RD_1LA0LD_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5069_22 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0LD_1LC0LC_1LF0RF_1RA0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE0RD_1RC0RC_1RF0LF_1LA0RD_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5069_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LD0LC_1RE1LG_1RF1RF_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RD0RC_1LE1RG_1LF1LF_0LA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5069_24 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LC_1RE0LA_0LA1RF_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RC_1LE0RA_0RA1LF_1LE0LG_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
