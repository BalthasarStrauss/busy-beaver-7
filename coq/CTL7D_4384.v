(* CTL7D_4384.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4384) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_00 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_1LG0LF_1LB1LC_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_1RG0RF_1RB1RC_0LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_01 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD1RA_1LB1LE_0LG0LD_---0RA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD1LA_1RB1RE_0RG0RD_---0LA_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_02 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LD0RA_1LE1RD_---0LF_1RF0LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_0RD0LA_1RE1LD_---0RF_1LF0RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_03 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD0RA_1LE1RC_---1LF_0LB1LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD0LA_1RE1LC_---1RF_0RB1RG_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_1RE0LC_1RA0LF_1RE1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LF1RD_1LE0RC_1LA0RF_1LE1RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_05 : ~halts (TM_from_str "1RB1RE_0RC0LC_1RD1RG_1LE1LE_0LF0LE_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1LD1LG_1RE1RE_0RF0RE_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_06 : ~halts (TM_from_str "1RB1RE_0RC0RC_0LD1RF_1LE---_0LG0RF_1RA0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LC_0RD1LF_1RE---_0RG0LF_1LA0LD_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_07 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD1RF_0LA1RD_1LB0LE_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1LD1LF_0RA1LD_1RB0RE_0LB0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_08 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD0LB_0RA1LF_1RD0RC_1LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD0RB_0LA1RF_1LD0LC_1RG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1RA1LB_0RG1LF_0RC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_1LA1RB_0LG1RF_0LC1LF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4384_10 : ~halts (TM_from_str "1RB1RE_1LC0LF_---0LD_1LE0LA_0RA1LB_1RG1LB_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_---0RD_1RE0RA_0LA1RB_1LG1RB_1LG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4384_11 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LA0LD_1RC0LF_1RA---_1LG0RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RA0RD_1LC0RF_1LA---_1RG0LE_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LG1LD_1RA0LF_---0RF_1RD0LD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RG1RD_1LA0RF_---0LF_1LD0RD_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1RA0LA_1LF0RE_0LG1LB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1LA0RA_1RF0LE_0RG1RB_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_14 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RE0LD_0LC1LE_1RF0RG_1RB0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LE0RD_0RC1RE_1LF0LG_1LB0LF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_0LB0LC_0RA1RF_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_0RB0RC_0LA1LF_1LG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4384_16 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LE---_0RB0RA_1LG0LE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RE---_0LB0LA_1RG0RE_1RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_17 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0LD_1LE0LC_0RA0LF_0LD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RF0RD_1RE0RC_0LA0RF_0RD1RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_18 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_19 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RE_0LE0LD_1LB1RA_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LE_0RE0RD_1RB1LA_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_20 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_0RE0LA_---1LF_1LC1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE1RD_0LE0RA_---1RF_1RC1LG_1RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_21 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RG1LD_0RE0LA_---1LF_1LC1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LG1RD_0LE0RA_---1RF_1RC1LG_1RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4384_22 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RD0RC_1LE1LB_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LB_1LD0LC_1RE1RB_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_23 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0LG_1RE0RC_0LA1RA_1LG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD0RG_1LE0LC_0RA1LA_1RG---_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4384_24 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
