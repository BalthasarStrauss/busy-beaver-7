(* CTL7D_6144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6144_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_---1RE_0RF0RE_1RB1RF_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_---1LE_0LF0LE_1LB1LF_0LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RB0LD_0RE0LG_1RF---_1RB1RD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LB0RD_0LE0RG_1LF---_1LB1LD_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_0RB0LE_1LA1LF_0LC---_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_0LB0RE_1RA1RF_0RC---_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1RA0LE_1LA0LF_1RF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_1LA0RE_1RA0RF_1LF1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6144_04 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA0LG_---0RE_1RF1RE_1LG1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA0RG_---0LE_1LF1LE_1RG1RA_0LF0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1LF_1LD0RA_0LE1RB_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1RF_1RD0LA_0RE1LB_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0LF_0LE1RA_1LB0RD_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0RF_0RE1LA_1RB0LD_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1LA_0LE0RF_1RD1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_0LD0RG_1RE1RA_0RE0LF_1LD1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RG_0LE---_0LD1RA_0RB1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LG_0RE---_0RD1LA_0LB1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_10 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1LA_1LE0RC_1LF0RF_1RA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1RA_1RE0LC_1RF0LF_1LA0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_11 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0RD_1LF1LE_0LF---_1LA0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0LD_1RF1RE_0RF---_1RA0RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_12 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RG_1RA0LE_---1LF_0RG1LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LG_1LA0RE_---1RF_0LG1RB_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6144_13 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0RA_0LE1LG_1RE1LF_0LD0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD0LA_0RE1RG_1LE1RF_0RD0RB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_14 : ~halts (TM_from_str "1RB1RA_1LC1LA_0RA0LD_0RE1LG_1RF0LC_1LA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0LA0RD_0LE1RG_1LF0RC_1RA0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_15 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0LD1RE_1RF---_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0RD1LE_1LF---_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6144_16 : ~halts (TM_from_str "1RB1RC_0LB1LA_0RD0RC_0RE0RG_1LD1RF_1LF1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB1RA_0LD0LC_0LE0LG_1RD1LF_1RF1RB_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_17 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD0RE_1LD1LA_1RF---_0RG1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD0LE_1RD1RA_1LF---_0LG1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_18 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0RC_1RE0LG_1LB---_0LF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LD0LC_1LE0RG_1RB---_0RF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_19 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD0RA_0LC1LE_0LF0LG_0RF1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD0LA_0RC1RE_0RF0RG_0LF1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_20 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LA1LC_0RB1LE_1LG0LF_1LD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1RA1RC_0LB1RE_1RG0RF_1RD---_1RB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_21 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LC1RA_1LE---_1LE1LB_0RG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_0RC1LA_1RE---_1RE1RB_0LG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_22 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RG1RE_0LA1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LG1LE_0RA1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6144_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1LA_0RB0RD_1LC0LF_1LG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1RA_0LB0LD_1RC0RF_1RG1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6144_24 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LG_1LE0RC_---0LF_1LB0LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD0RG_1RE0LC_---0RF_1RB0RA_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
