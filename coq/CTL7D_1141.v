(* CTL7D_1141.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1141) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_00 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RA1RD_1RF1LE_1LB1LD_---1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LA1LD_1LF1RE_1RB1RD_---1LG_1RC0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_01 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE0LD_1LC0LG_1LF0RF_0LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE0RD_1RC0RG_1RF0LF_0RG0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LE0LD_0LC0RD_0RF---_1LA1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RE0RD_0RC0LD_0LF---_1RA1LF_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_03 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RE1RD_1LF0RC_1LD---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LE1LD_1RF0LC_1RD---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1141_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1RB1RE_0RF1LA_0RG1RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1LB1LE_0LF1RA_0LG1LC_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LE1RD_0RF1RE_0RB0LF_0RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RE1LD_0LF1LE_0LB0RF_0LG1RF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1141_06 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RA1LD_1RE0LA_1LB0RF_0LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LA1RD_1LE0RA_1RB0LF_0RC1LE_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_07 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RE_1LE0RB_0RA0LF_0LE1LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LE_1RE0LB_0LA0RF_0RE1RG_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_08 : ~halts (TM_from_str "1RB0LA_1RC0LB_1LD1RG_1RE0LD_1RF---_1LB0RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_1RD1LG_1LE0RD_1LF---_1RB0LB_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_09 : ~halts (TM_from_str "1RB0LA_1RC0LD_1RD0RG_1LE1RF_---1LA_0RB1LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1LD0LG_1RE1LF_---1RA_0LB1RC_0LF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RA_---0LE_0LG0LF_1LE1LC_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LA_---0RE_0RG0RF_1RE1RC_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1141_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_0RF1LE_1LA0LB_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_0LF1RE_1RA0RB_0LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_12 : ~halts (TM_from_str "1RB0LA_1RC0RD_0RD1LE_1LE0RA_0LF0LG_0RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0LD1RE_1RE0LA_0RF0RG_0LA1RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_13 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD1RF_1LA1LE_0RA0LD_0RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD1LF_1RA1RE_0LA0RD_0LG0LD_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_14 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD---_0RB0LE_0LA1LF_1RG1LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD---_0LB0RE_0RA1RF_1LG1RD_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1141_15 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0LE_1LE0RC_0RC1LA_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0RE_1RE0LC_0LC1RA_---0LG_1LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_16 : ~halts (TM_from_str "1RB0LB_0LC0RA_1RD1LB_0RE---_1RF1RD_0LF1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_1LD1RB_0LE---_1LF1LD_0RF1LG_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_17 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD1LD_1LA0LG_1RD1RF_1RD---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LD1RD_1RA0RG_1LD1LF_1LD---_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_18 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LE1LD_0LE0LG_1LA1RA_1RE---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0RE1RD_0RE0RG_1RA1LA_1LE---_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_19 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LD_1LE0RF_0LF1LD_0LA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RD_1RE0LF_0RF1RD_0RA1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_20 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LE_1LE0RF_0LF1LD_0LA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RE_1RE0LF_0RF1RD_0RA1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_21 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0LA_0LF0LF_1RC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0RA_0RF0RF_1LC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_22 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0LB_1RF1LF_0LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0RB_1LF1RF_0RD0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1141_23 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RA_0LE1LA_1RF1LC_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_1RD0LA_0RE1RA_1LF1RC_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1141_24 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RD_0RG1LE_1LA0LF_1RC1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RD1LD_0LG1RE_1RA0RF_1LC1RB_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
