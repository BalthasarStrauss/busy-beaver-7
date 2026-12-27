(* CTL7D_3053.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3053) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE0RG_1RF1LF_0LB0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE0LG_1LF1RF_0RB0LA_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RA_0LE0LD_0RG1LA_1RA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LA_0RE0RD_0LG1RA_1LA0RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RG_---0LA_1LA0LF_0LD0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LG_---0RA_1RA0RF_0RD0RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3053_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RB_0RB0LA_0LB0LD_0RG---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LB_0LB0RA_0RB0RD_0LG---_0LC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0LB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0RB0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RF_0LA1LA_1LC0LE_---0RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LF_0RA1RA_1RC0RE_---0LD_1RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LE_1LA---_1RF0LC_1LE1LB_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RE_1RA---_1LF0RC_1RE1RB_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD0RB_0RE---_1LE1LA_0RG0LF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD0LB_0LE---_1RE1RA_0LG0RF_0RC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LD1LC_1RE1LA_1RB0LG_1LE1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RD1RC_1LE1RA_1LB0RG_1RE1RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE1LA_1LC1RD_1RD0RB_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RE1RA_1RC1LD_1LD0LB_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0RE0LA_0RA1RE_0LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_0LE0RA_0LA1LE_0RB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_12 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LA_0RE1RG_1RC0RF_1LA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA1RA_0LE1LG_1LC0LF_1RA0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3053_13 : ~halts (TM_from_str "1RB1LF_0LC1RG_---1LD_1LE1RD_0RA0LA_1RB0LD_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_---1RD_1RE1LD_0LA0RA_1LB0RD_1LC1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_14 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LA_1RE0RG_1LC1LC_0LC1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RA_1LE0LG_1RC1RC_0RC1RF_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_15 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA0RD_0LB1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA0LD_0RB1RG_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_16 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0LE_1LE---_0RA0LB_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0RE_1RE---_0LA0RB_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_17 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LC0LD_1LA0RA_0RA0RF_1RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RC0RD_1RA0LA_0LA0LF_1LG0RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_18 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_0RA1RE_1RG0LA_0RG0LE_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LD1RC_0LA1LE_1LG0RA_0LG0RE_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_19 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE1RD_1LG0LE_1LB0RC_1LD---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1LE1LD_1RG0RE_1RB0LC_1RD---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_20 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_0RG1RE_0RC0RB_0LE1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1RA_0LG1LE_0LC0LB_0RE1RC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3053_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LF0LD_1LA1LC_1LA1RB_---0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RF0RD_1RA1RC_1RA1LB_---0RG_0RE1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB1LD_1LA1LF_1RB1LE_---0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB1RD_1RA1RF_1LB1RE_---0RG_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_23 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_0RG1RE_0RA0RF_1LB1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD0RB_0LG1LE_0LA0LF_1RB1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3053_24 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE1LD_0LE0LA_1RF0LE_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LE1RD_0RE0RA_1LF0RE_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
