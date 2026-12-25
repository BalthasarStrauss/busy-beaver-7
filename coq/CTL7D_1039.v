(* CTL7D_1039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LA0LD_1RE0LE_0RF1LG_1LC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_0RA0RD_1LE0RE_0LF1RG_1RC1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1039_01 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LE0LD_0LB1LB_0LF0LG_1RF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RE0RD_0RB1RB_0RF0RG_1LF0LA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LD_1LE1LF_1LB---_0RG1LC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RD_1RE1RF_1RB---_0LG1RC_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD1LB_0RA1RD_0LC1RE_1LF0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD1RB_0LA1LD_0RC1LE_1RF0LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1039_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_0RE1LB_---1LC_1LA1RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_0LE1RB_---1RC_1RA1LA_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_06 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD1LC_1LG1RE_0LC1RA_1LF0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD1RC_1RG1LE_0RC1LA_1RF0RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1039_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1LE0RG_1RA0LC_0RE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD0RC_1RE0LG_1LA0RC_0LE0RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE0LD_0RC0RG_1LF0LC_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE0RD_0LC0LG_1RF0RC_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LC0LD_1RE1LD_0RC1RA_0RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RC0RD_1LE1RD_0LC1LA_0LG0RA_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC1RG_1RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC1LG_1LA1LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_1RF0RG_1LF1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_1LF0LG_1RF1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LF1RD_0RG0LE_---1LA_0RA1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RF1LD_0LG0RE_---1RA_0LA1RD_0LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LG_1RA0RF_0RE0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RG_1LA0LF_0LE0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_14 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE0LD_1LA1LG_1RA1RE_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE0RD_1RA1RG_1LA1LE_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LB_1LE1LD_0RB0LE_1RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RB_1RE1RD_0LB0RE_1LG1LE_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RD1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_18 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE1LD_1RF1LG_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE1RD_1LF1RG_1LA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_19 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LG_1LE0LE_0LF0LD_0RG0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RG_1RE0RE_0RF0RD_0LG0RD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_20 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF1LE_1RG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF1RE_1LG0RF_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_21 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LF_1RE1RG_1LB0LB_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RF_1LE1LG_1RB0RB_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_22 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0LG_1LE1LD_1RA0LC_1RB1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0RG_1RE1RD_1LA0RC_1LB1RE_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1039_23 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RA_1LE0LD_1RC0LD_1LG0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0LA_1RE0RD_1LC0RD_1RG0LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1039_24 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LD_1LE1LC_1RA1LB_1RG0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RD_1RE1RC_1LA1RB_1LG0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
