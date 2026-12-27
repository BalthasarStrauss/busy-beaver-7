(* CTL7D_5412.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0RD_0RG0LE_1LF0RC_1RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0LD_0LG0RE_1RF0LC_1LA0RB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5412_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LB_0RE1LB_1RA0LA_1RE1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RB_0LE1RB_1LA0RA_1LE1LB_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5412_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LE0LD_1RA0LG_1LD---_0RA1LD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RE0RD_1LA0RG_1RD---_0LA1RD_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_03 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_04 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_05 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_06 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1RD_1LE0LB_1RA1RC_1LA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1LD_1RE0RB_1LA1LC_1RA0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5412_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE1LD_1LB1RA_0LB0RD_1RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LE1RD_1RB1LA_0RB0LD_1LG1LB_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE0LC_0RA1RE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE0RC_0LA1LE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_09 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1LF_1LE1RD_1RC0LD_1RG1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1RF_1RE1LD_1LC0RD_1LG1LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_10 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1LF_1LE1RD_1RC0LD_1RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1RF_1RE1LD_1LC0RD_1LG1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_11 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LA_0RG0LE_1LB0LB_1RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1RA_0LG0RE_1RB0RB_1LD1LA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_12 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0LF_1LE1LA_0LC1LC_0RD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0RF_1RE1RA_0RC1RC_0LD1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LA_1RE1RA_0LF0RC_0LC1LF_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RA_1LE1LA_0RF0LC_0RC1RF_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_14 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_15 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RF_1LE---_1RB1LF_0LE0LG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LF_1RE---_1LB1RF_0RE0RG_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5412_16 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD0RB_1LD0LE_0LF0LE_0RA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD0LB_1RD0RE_0RF0RE_0LA1RC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_17 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD1LB_1RE1RD_0RA0RD_0LB1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD1RB_1LE1LD_0LA0LD_0RB1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RB0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5412_19 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD0LD_1RE0LA_0RC1RF_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD0RD_1LE0RA_0LC1LF_1LA0LE_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_20 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RE1LD_0RB1RF_0RA1RE_1LB0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LE1RD_0LB1LF_0LA1LE_1RB0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_21 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_1LB---_0RF0LD_0RG0RA_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_1RB---_0LF0RD_0LG0LA_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_0RB0LE_0LF0LC_0RB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_0LB0RE_0RF0RC_0LB1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_23 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD1LG_---1RE_1LF0LC_0LB1LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0RD1RG_---1LE_1RF0RC_0RB1RB_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5412_24 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1LA_---0LE_1LA0LF_1LE1RF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1RA_---0RE_1RA0RF_1RE1LF_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
