(* CTL7D_1751.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1751) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RD_1LA0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LD_1RA0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RE_1LA0LA_1RB1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LE_1RA0RA_1LB1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RG_1LA0LA_1RB1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LG_1RA0RA_1LB1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE1RA_1LA0LF_1LE0RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE1LA_1RA0RF_1RE0LF_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LC1LF_1LA1LC_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RC1RF_1RA1RC_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_1LA0RE_0RF0LA_0LD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LC_1RA0LE_0LF0RA_0RD1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_06 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RG_1LB0RE_1RF0LA_1RD---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LG_1RB0LE_1LF0RA_1LD---_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1751_07 : ~halts (TM_from_str "1RB0LF_0LB1LC_0RD1RG_1RF1RE_1RC---_1LA0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0LD1LG_1LF1LE_1LC---_1RA0RF_1LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_08 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LD0RB_1RE1LC_0RF---_0RG1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RC_0RD0LB_1LE1RC_0LF---_0LG1LE_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE---_1RC0RC_1LA0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE---_1LC0LC_1RA0RG_1LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_10 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1RD_0RB1LE_1LD1LF_0LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1LD_0LB1RE_1RD1RF_0RE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_11 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_0RE1LA_1LF0LB_1RG0LD_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_0LE1RA_1RF0RB_1LG0RD_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE1RG_0LC0LA_0RG0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LC_1RE1LG_0RC0RA_0LG0RA_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0RD_1LE0RE_0LA1LD_0LB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0LD_1RE0LE_0RA1RD_0RB1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_14 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LE_1LC0RG_0LF---_1RA0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1RE_1RC0LG_0RF---_1LA0RG_1RA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1751_15 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RG_1RE1LA_0LA1LF_1LE0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LG_1LE1RA_0RA1RF_1RE0LD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1751_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0LA1LA_0LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0RA1RA_0RD1RF_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RD_1RB---_1LF1RG_1RD1LA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LD_1LB---_1RF1LG_1LD1RA_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_18 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LB_0RE1LF_1RD0LD_0LC0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RD1RB_0LE1RF_1LD0RD_0RC0LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_19 : ~halts (TM_from_str "1RB0LF_1LC---_1LC0RD_1RB1RE_1LF1RC_0LA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RC0LD_1LB1LE_1RF1LC_0RA1RG_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_20 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RA0LA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LA0RA_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_21 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RA0RD_---1RE_0RF1RC_1LG1RG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LA0LD_---1LE_0LF1LC_1RG1LG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_22 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_1LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_1RC0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_23 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RE0LD_1LB1LB_1RA0RC_---1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LE0RD_1RB1RB_1LA0LC_---1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1751_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LD_0LE1LG_1LA1LB_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RD_0RE1RG_1RA1RB_0LG1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
