(* CTL7D_4381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC0RA_0RG0RF_---1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC0LA_0LG0LF_---1LB_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD---_1LA1RE_1RD0LE_0RG1RB_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD---_1RA1LE_1LD0RE_0LG1LB_1RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RG0LE_1RA0LD_0RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LG0RE_1LA0RD_0LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RE_1LB0LA_0RB1RA_1RG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LE_1RB0RA_0LB1LA_1LG1RA_---0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_04 : ~halts (TM_from_str "1RB1LE_0LC0LF_1LD1LC_1RA0LA_1RG0LD_0RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RF_1RD1RC_1LA0RA_1LG0RD_0LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_05 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RG0LD_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_1LG0RD_---1LG_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_06 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_1LA1RB_0LF0LA_1RF1LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_1RA1LB_0RF0RA_1LF1RD_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_07 : ~halts (TM_from_str "1RB1LE_0LC1LF_---1LD_0LE0RD_1LA1LB_0RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---1RD_0RE0LD_1RA1RB_0LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD1RA_0LE---_1RF0LA_1LG1LF_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD1LA_0RE---_1LF0RA_1RG1RF_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LC0LD_1RE1LD_0RF1LC_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RC0RD_1LE1RD_0LF1RC_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA1LG_0LA0LE_---1RC_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA1RG_0RA0RE_---1LC_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1RD1LA_0LA0LB_1RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1LD1RA_0RA0RB_1LG0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4381_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_1LF0LC_1LC0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_1RF0RC_1RC0RG_0RA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_13 : ~halts (TM_from_str "1RB1LE_1LC0LA_---1LD_1LA0RG_0RF0LG_0RA1RE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_---1RD_1RA0LG_0LF0RG_0LA1LE_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_14 : ~halts (TM_from_str "1RB1LE_1LC0LA_1RD1LB_0RF0RE_0LG0LC_1LC1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_1LD1RB_0LF0LE_0RG0RC_1RC1LF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_15 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LG1LD_1LE0LC_1RF0LD_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RG1RD_1RE0RC_1LF0RD_1LA0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_17 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LG_1RA1RB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RG_1LA1LB_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_18 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RE1RD_---0LA_1RF0RF_0RG0LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LE1LD_---0RA_1LF0LF_0LG0RG_1RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_19 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RF_1LE1RB_1LB0LA_1LB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LF_1RE1LB_1RB0RA_1RB0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4381_20 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_1LB0LA_0LB1LG_0LD0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_1RB0RA_0RB1RG_0RD0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_21 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD---_1RB1LA_1LA0LG_1LG0RD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD---_1LB1RA_1RA0RG_1RG0LD_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_22 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_1LG1LA_1RB---_1RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_1RG1RA_1LB---_1LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_23 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_0RA1LD_0LF0LA_0LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_0LA1RD_0RF0RA_0RD1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4381_24 : ~halts (TM_from_str "1RB1LE_1RC1LC_1RD1RF_1LE0RB_1LC1LA_1RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1LD1LF_1RE0LB_1RC1RA_1LG0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
