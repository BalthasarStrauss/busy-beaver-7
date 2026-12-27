(* CTL7D_5799.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5799) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_00 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD---_1LE0LG_0LA0LF_0RA1LD_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD---_1RE0RG_0RA0RF_0LA1RD_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_01 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LF1RD_1RE1RD_1LB0LG_0LE---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1RF1LD_1LE1LD_1RB0RG_0RE---_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_1LB0LC_1LA0RF_1RB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RA_1RB0RC_1RA0LF_1LB0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LC0LC_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1RC0RC_0RF---_1LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LG0LC_0RF0RE_---0RB_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1RG0RC_0LF0LE_---0LB_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LC1RD_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_1RC1LD_0RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1LE_0LA1LA_0RB0LF_---0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1RE_0RA1RA_0LB0RF_---0RB_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_07 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0LA0LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0RA0RG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_08 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RG_---0LE_1LF1LE_0RC1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LG_---0RE_1RF1RE_0LC1LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5799_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_1RF1LE_1LD0LE_1LE0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_1LF1RE_1RD0RE_1RE0LA_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RG_0LA---_1LF1RB_1LA0LD_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LG_0RA---_1RF1LB_1RA0RD_0RA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5799_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD---_0LA0RF_1LA0LF_0LD1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD---_0RA0LF_1RA0RF_0RD1LG_0LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD---_0LD1RA_0LF0RB_1RG0RF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD---_0RD1LA_0RF0LB_1LG0LF_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LD1RA_0RA0LF_0LF0LE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RD1LA_0LA0RF_0RF0RE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_14 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD---_0LD1RA_1RG0RF_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD---_0RD1LA_1LG0LF_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0RF_1LA0LG_0LC---_0RA1LC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0LF_1RA0RG_0RC---_0LA1RC_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LE_0LF0RG_0LC1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA0RE_0RF0LG_0RC1LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_1LA1LA_1RF---_0LB0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_1RA1RA_1LF---_0RB0LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_---0LD_1LE1RF_0RD0LB_1LA1RG_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_---0RD_1RE1LF_0LD0RB_1RA1LG_1LF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_19 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RG_1LF0LE_0RF0LD_1RC0RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LG_1RF0RE_0LF0RD_1LC0LA_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_20 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LA1RG_1LF0LE_0RD0RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD---_1RA1LG_1RF0RE_0LD0LG_1LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_21 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD0RG_1LE0RG_1LB---_1LA1LC_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0LD0LG_1RE0LG_1RB---_1RA1RC_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_22 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RE1RD_1LF1LA_1LE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LD_0LE1LD_1RF1RA_1RE0LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_23 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RD_0RE1RD_1LF1LA_1RE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0LD_0LE1LD_1RF1RA_1LE0LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5799_24 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_1RE1RB_0LA1LF_---1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LB_1LE1LB_0RA1RF_---1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
