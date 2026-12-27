(* CTL7D_4820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LF1RD_0RE1RA_1RC0RB_0LA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RF1LD_0LE1LA_1LC0LB_0RA0RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RD0LE_0RB0LF_1LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LD0RE_0LB0RF_1RC1RD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_02 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LD_1RE0LB_0RF1RA_0RD1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_0RD1RD_1LE0RB_0LF1LA_0LD1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4820_03 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE0LB_1LF0LE_1RB0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE0RB_1RF0RE_1LB0RC_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4820_04 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE0LB_1LF0LE_1RB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE0RB_1RF0RE_1LB0RC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4820_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RE_1RE---_1RF1LE_0RA0LB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LE_1LE---_1LF1RE_0LA0RB_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_06 : ~halts (TM_from_str "1RB0RG_0RC0RF_0RD0LC_1LE---_1LF0LF_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0LD0RC_1RE---_1RF0RF_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RA_1LB1LG_0LF1LF_---0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1LA_1RB1RG_0RF1RF_---0RD_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1LE0LE_1LF0LD_1LC0RC_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA0RD_1RE0RE_1RF0RD_1RC0LC_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF0LD_0RE1RF_1LC---_0RA1LB_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RF0RD_0LE1LF_1RC---_0LA1RB_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0LB_0LE0LC_0RA---_1LA1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD0RB_0RE0RC_0LA---_1RA1LE_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4820_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LC_1RE1LG_0RF0RF_1LA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RC_1LE1RG_0LF0LF_1RA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4820_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1LD_1RE1LC_0RE1RF_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD1RD_1LE1RC_0LE1LF_1LA0RC_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1LD_1RC0LE_1RF0LD_1RA---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LB1RD_1LC0RE_1LF0RD_1LA---_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RE1RG_1RF0LC_0RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LF0RD_1LE1LG_1LF0RC_0LA1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4820_15 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1LA0LF_---0RC_0LA0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA1RD_1RA0RF_---0LC_0RA0RG_1RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1RD0RA_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RD_1LD0LA_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_18 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LD0LC_0RE0LB_1RF0LB_0RA1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_0RD0RC_0LE0RB_1LF0RB_0LA1LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB1LD_1LA0LC_1LC0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB1RD_1RA0RC_1RC0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1LD_1RA1LF_1LG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1RD_1LA1RF_1RG0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_21 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE1LD_1LA0LC_1LC0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE1RD_1RA0RC_1RC0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LB_0RE0LE_1RA1RB_0RD1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RB_0LE0RE_1LA1LB_0LD1RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_23 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1RE1LF_0LD0RG_1LD0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1LE1RF_0RD0LG_1RD0RB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4820_24 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
