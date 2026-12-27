(* CTL7D_4868.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4868) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LE_1RA0LE_1LC1LD_1RG0RD_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RE_1LA0RE_1RC1RD_1LG0LD_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4868_01 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LC_1LE1RC_1RA1LD_0RG1RA_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0RC_1RE1LC_1LA1RD_0LG1LA_1RG1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_02 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0RB_1RE0LB_1RF---_1LG1RD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1LD0LB_1LE0RB_1LF---_1RG1LD_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1LE_1RA1LC_1LB1RE_0RB0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1RE_1LA1RC_1RB1LE_0LB0LG_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_1LA0LE_1LG1RD_0LD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LC_1RA0RE_1RG1LD_0RD1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_06 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD1RG_1LE0RC_1LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD1LG_1RE0LC_1RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_07 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD1RB_1LE0LD_1LA0LG_---1RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD1LB_1RE0RD_1RA0RG_---1LG_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_08 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LC0LD_1RA1LE_1LD0RG_0LB1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RC0RD_1LA1RE_1RD0LG_0RB1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_0LF1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_0RF1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LC_1LE0LC_0RF1LD_---1RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RC_1RE0RC_0LF1RD_---1LA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_11 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RA_1LE0LD_1LA1LG_0RE0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1LA_1RE0RD_1RA1RG_0LE0LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_12 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB0LG_0RG---_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB0RG_0LG---_1RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_13 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB1LE_1RG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB1RE_1LG1RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_14 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB1LG_0RE---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB1RG_0LE---_1RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_15 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD---_0RE0LE_0LA1RE_1LG1RF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD---_0LE0RE_0RA1LE_1RG1LF_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_16 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD---_1LE0RE_1LG0LF_1LE1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0LC_1LD---_1RE0LE_1RG0RF_1RE1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_17 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LB_0RE1LC_1RF1RA_1LD0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RC_0RD1RB_0LE1RC_1LF1LA_1RD0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4868_18 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RD1LC_1RF1RE_0LB1LE_0RA---_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LD1RC_1LF1LE_0RB1RE_0LA---_1LF1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_19 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RE1LD_1LC0LG_1RA0RF_---1RE_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1LE1RD_1RC0RG_1LA0LF_---1LE_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_20 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LE0RD_1LB---_0LF1LA_0RA0LE_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RE0LD_1RB---_0RF1RA_0LA0RE_0LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_21 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LG0RD_1LE0RA_1LF---_1LB1LE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RG0LD_1RE0LA_1RF---_1RB1RE_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4868_22 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LG0RD_1LE0RA_1LF---_1LB1RA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RG0LD_1RE0LA_1RF---_1RB1LA_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4868_23 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE0LB_1LF0LE_1RB0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE0RB_1RF0RE_1LB0RC_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4868_24 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE1RB_1LF0LE_1RB0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE1LB_1RF0RE_1LB0RC_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
