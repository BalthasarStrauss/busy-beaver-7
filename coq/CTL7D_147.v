(* CTL7D_147.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 147) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_147_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LE_0RB0LF_1RC0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RE_0LB0RF_1LC0RA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_01 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LA_0RE0RA_1LA0RF_---1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RA_0LE0LA_1RA0LF_---1LG_0RB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_02 : ~halts (TM_from_str "1RB1LG_1LC---_1LC1LD_1LE0LE_1LF0RC_1RA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RC1RD_1RE0RE_1RF0LC_1LA0RD_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_03 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RG1RD_---0RE_1RF0LE_0RB0RC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LG1LD_---0LE_1LF0RE_0LB0LC_0RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_04 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LB_0RA0LB_1LA0RF_1RD---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RB_0LA0RB_1RA0LF_1LD---_1LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LF0RD_---1RE_0RC0RG_1RA0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RF0LD_---1LE_0LC0LG_1LA0RB_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LA0LD_0RE0LC_0RF---_0LG1RD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RA0RD_0LE0RC_0LF---_0RG1LD_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_147_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LA1RD_0RF1LE_0LC0LB_---1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RA1LD_0LF1RE_0RC0RB_---1LG_1RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1LE0RC_1RC1LD_0RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LF0RD_1RE0LC_1LC1RD_0LB0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RB1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LB1LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD1LD_1LA0LB_1LF0RF_0RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD1RD_1RA0RB_1RF0LF_0LD1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RB1LD_1LA0LB_1LF0RF_0RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LB1RD_1RA0RB_1RF0LF_0LD1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB0LD_0LE0LA_0RB1LD_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB0RD_0RE0RA_0LB1RD_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RF0LD_0LE0LA_0RC1LD_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LF0RD_0RE0RA_0LC1RD_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_14 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_15 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LD0LB_1RA0RA_1LA1RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RD0RB_1LA0LA_1RA1LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_16 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1RE0LA_1RB0RG_0RD0RE_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1LE0RA_1LB0LG_0LD0LE_0LC1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_17 : ~halts (TM_from_str "1RB1LG_1LC1RF_---1LD_0LE0RC_1LA1RB_1LF0RE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---1RD_0RE0LC_1RA1LB_1RF0LE_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_18 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LG1LD_0RE0LB_---1RB_0RC1RD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RG1RD_0LE0RB_---1LB_0LC1LD_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_19 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_20 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE0LA_0LF0RF_0RB0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LE_1RE0RA_0RF0LF_0LB0RA_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_21 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE0LA_0LF0RF_0RB0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LE_1RE0RA_0RF0LF_0LB0RA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_22 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RA_0RE0LG_1RF0LA_1LA0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LA_0LE0RG_1LF0RA_1RA0RE_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_23 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RF_1LE0LE_0LA1LD_0RG0RF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LF_1RE0RE_0RA1RD_0LG0LF_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_147_24 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD0RB_1LE0RD_0LF0LE_1LB1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD0LB_1RE0LD_0RF0RE_1RB1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
