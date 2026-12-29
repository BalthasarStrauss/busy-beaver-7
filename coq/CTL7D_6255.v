(* CTL7D_6255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_00 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LE1RA_1LG1RE_0LC0RF_0RB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RE1LA_1RG1LE_0RC0LF_0LB0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RA_0RB0LE_0LD0LA_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LA_0LB0RE_0RD0RA_1LG0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_02 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD0RC_1LA---_1LF0RC_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD0LC_1RA---_1RF0LC_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0LG_1RB1LD_0RF0LD_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0RG_1LB1RD_0LF0RD_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0LA1LC_0LF0LE_1LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_0RA1RC_0RF0RE_1RA1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD1RG_0LD1RA_0RB1RF_0LA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD1LG_0RD1LA_0LB1LF_0RA0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1LF_1LE---_0LE1RA_1LF0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1RF_1RE---_0RE1LA_1RF0LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_07 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD0RF_0LE1RA_0LD1RB_0RB0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD0LF_0RE1LA_0RD1LB_0LB0LG_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6255_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_---0LD_1LE1RB_0RF1LD_1RA0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_---0RD_1RE1LB_0LF1RD_1LA0LG_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6255_09 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1LD_1RE0LG_0RF0RE_1RA1LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RE1RD_1LE0RG_0LF0LE_1LA1RC_0RG1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_10 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RE_0LD0LE_1RA1RF_0RA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LE_0RD0RE_1LA1LF_0LA---_0LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_11 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LA_0RB0RD_1LF0RF_1RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RA_0LB0LD_1RF0LF_1LA0LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_12 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RD1LE_1LB0LF_0RA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LD1RE_1RB0RF_0LA0RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_13 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LF_0RE---_1LF0LA_1LG1LE_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RF_0LE---_1RF0RA_1RG1RE_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_14 : ~halts (TM_from_str "1RB1RB_1RC0LG_1LD1LC_0RE0LD_1RF0RG_1RA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RG_1RD1RC_0LE0RD_1LF0LG_1LA1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_15 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_1RF0RG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_1LF0LG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_16 : ~halts (TM_from_str "1RB1RC_1LB1LA_0RD0RC_0RE0LB_1LF0RG_0LF1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_0LD0LC_0LE0RB_1RF0LG_0RF1RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_17 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LD1LA_0RG1LF_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RD1RA_0LG1RF_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_18 : ~halts (TM_from_str "1RB1RD_1LC---_0LA0RA_1RE0RD_1LF0RE_0LG1RG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RA0LA_1LE0LD_1RF0LE_0RG1LG_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_0RE0LE_1LA0RF_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RC_0LE0RE_1RA0LF_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_20 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_1RG1LF_0RB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_1LG1RF_0LB0LF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_21 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RG1RE_0RD1LF_0RB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LG1LE_0LD1RF_0LB0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_22 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1LA_0RB0RD_1LC0LF_0LG1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1RA_0LB0LD_1RC0RF_0RG1LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6255_23 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0RG_1LE0RE_1RD0LF_1LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD0LG_1RE0LE_1LD0RF_1RB0RA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6255_24 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LB1RD_1LB0RE_0RF0RG_1LD---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_0RB1LD_1RB0LE_0LF0LG_1RD---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
