(* CTL7D_5023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5023) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LB_1RD---_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RE1RD_1RC0RB_1LD---_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1RE0LF_1LF1LC_0LA1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1LE0RF_1RF1RC_0RA1RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0LF_1LE0RF_0RA0LF_1RB1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0RF_1RE0LF_0LA0RF_1LB1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LC0LD_0RA0LE_1RF0RB_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RC0RD_0LA0RE_1LF0LB_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RD_1LE0LF_1LA0RF_0RC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LD_1RE0RF_1RA0LF_0LC1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC0LD_0RE0LE_0LF0RB_0RA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC0RD_0LE0RE_0RF0LB_0LA---_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC0LD_0RE0LE_1RF0RB_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC0RD_0LE0RE_1LF0LB_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_07 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RB_1RE1LE_0RC1LF_---1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LB_1LE1RE_0LC1RF_---1RD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RF_1LE0LE_0LA1LD_0RD1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LF_1RE0RE_0RA1RD_0LD1LB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RB_1LE1LD_0RF1LD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1LB_1RE1RD_0LF1RD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_10 : ~halts (TM_from_str "1RB0LG_1LC0LC_1LE1LD_0LB1RG_0LF0LA_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1RE1RD_0RB1LG_0RF0RA_1LA0RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5023_11 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LD0LC_1RE0LA_0RF1RD_1RB0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RD0RC_1LE0RA_0LF1LD_1LB0RD_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0LD_1RD0RE_1LF1LA_1RA0LB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---0RD_1LD0LE_1RF1RA_1LA0RB_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_0LE0LG_1LF0RG_1RG0LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_0RE0RG_1RF0LG_1LG0RB_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE0LD_1LB0LA_0RF---_1RA0RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE0RD_1RB0RA_0LF---_1LA0LF_1RD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5023_15 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RD1LD_0RE1RA_0LC1LF_1RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LD1RD_0LE1LA_0RC1RF_1LB0RA_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_16 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1LE0RF_1LA0LD_1LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1RE0LF_1RA0RD_1RD0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_17 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE---_1LF0RG_1RG0LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE---_1RF0LG_1LG0RF_0RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5023_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE1LA_---0RB_1RF1RE_1RA0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE1RA_---0LB_1LF1LE_1LA0LF_1RG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LD_1LC0RF_1LA0LC_1RC1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1RD_1RC0LF_1RA0RC_1LC1LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5023_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LE0LD_1RF1RA_1RG1RE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1RE0RD_1LF1LA_1LG1LE_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5023_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE1RA_1RG1RF_1RE---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1LE1LA_1LG1LF_1LE---_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5023_22 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LF0RD_0LA0RE_1RC0LF_1LE0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1RF0LD_0RA0LE_1LC0RF_1RE0RB_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_23 : ~halts (TM_from_str "1RB0LG_1LC1LF_---0LD_1RE1LD_1RF1LA_0RA0LE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_---0RD_1LE1RD_1LF1RA_0LA0RE_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5023_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1RD_---0RE_1LE0LF_0RA0RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD1LD_---0LE_1RE0RF_0LA0LB_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
