(* CTL7D_6411.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6411) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LD1LE_1LA0RC_0LB1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LF_1RD1RE_1RA0LC_0RB1RG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_02 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_---1LE_1RG0RA_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_---1RE_1LG0LA_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_03 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RC_1LF1LE_---0LA_0LD0RE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LC_1RF1RE_---0RA_0RD0LE_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6411_04 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD0LF_1RE1RC_1LF0RG_0LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD0RF_1LE1LC_1RF0LG_0RC1RE_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6411_05 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LE1LD_1LB1LF_0RA---_0RG0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RE1RD_1RB1RF_0LA---_0LG0RG_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RA1RE_0RB0RF_0LD0RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_07 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0LE0RE_1RF---_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0RE0LE_1LF---_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_08 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LF_0RE---_1LF0LA_0LG1LE_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RF_0LE---_1RF0RA_0RG1RE_1LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6411_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RA1LE_---1LF_1LC0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LA_1LA1RE_---1RF_1RC0RG_1LF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_10 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LG1LD_0LE---_1RF1RA_0RA0RF_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RG1RD_0RE---_1LF1LA_0LA0LF_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_11 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LD1RC_0RF1LE_0LD0RA_1RC1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RD1LC_0LF1RE_0RD0LA_1LC1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_12 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0LD_1LD0RE_---1LF_0LF1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0RD_1RD0LE_---1RF_0RF1LA_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_13 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RF_0LE1LB_1LG1RA_1LE0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LF_0RE1RB_1RG1LA_1RE0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LC_0RE1RF_1LG1RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0RE1RD_---0RC_0LE1LF_1RG1LB_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_15 : ~halts (TM_from_str "1RB1RC_1LC0RC_0LE1RD_0RF0RC_1RF0LG_0RB---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_0RE1LD_0LF0LC_1LF0RG_0LB---_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_16 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LC1RA_0RE---_1LE1LB_0RG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_0RC1LA_0LE---_1RE1RB_0LG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6411_17 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD---_1RE1LF_1RC1RG_1LG1LA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD---_1LE1RF_1LC1LG_1RG1RA_0LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_18 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RD1LB_---0RA_1RG1RF_0RA1LA_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LD1RB_---0LA_1LG1LF_0LA1RA_0LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_0RF1RA_0LD1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_0LF1LA_0RD1RA_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_20 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RA_1LB1LD_1LE0LF_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LA_1RB1RD_1RE0RF_0LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_21 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LG1RD_0LB0RC_0RF---_1LC0RE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0RG1LD_0RB0LC_0LF---_1RC0LE_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LB1LD_0LE0LD_0RF0RC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RB1RD_0RE0RD_0LF0LC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE0LD_0LC0LF_1RA0RG_0LB0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LE0RD_0RC0RF_1LA0LG_0RB0LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6411_24 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RB_1RG0LE_1LA1LF_0LC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0LB_1LG0RE_1RA1RF_0RC1RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
