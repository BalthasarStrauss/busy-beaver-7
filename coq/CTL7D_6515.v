(* CTL7D_6515.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6515) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RE1LD_1LC0LC_1LF1RA_0RG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1LE1RD_1RC0RC_1RF1LA_0LG0RG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD0RA_0LE1LE_1LB1LC_1RE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0RD0LA_0RE1RE_1RB1RC_1LE0RG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_02 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LE1LD_0LC1RG_0RA0LD_1RD---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RE1RD_0RC1LG_0LA0RD_1LD---_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1LC_1LF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1RC_1RF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC1LG_1RA0LC_0RE0LF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC1RG_1LA0RC_0LE0RF_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_05 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_1RB0RE_1RA0LG_0RB0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_1LB0LE_1LA0RG_0LB0LF_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_1RE0LA_0LA---_1LB1RA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LF0RD_1LE0RA_0RA---_1RB1LA_1RF1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6515_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_0LD0RF_0LE1LD_1RA1LC_0RB1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_0RD0LF_0RE1RD_1LA1RC_0LB1LA_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_08 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE---_0LB1LB_0RA0LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RG_1RF0RD_1RE---_0RB1RB_0LA0RC_1LF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1RB_1LE0RA_1LB0LE_0RD1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD1LB_1RE0LA_1RB0RE_0LD1RA_---0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1RA0RC_0LF---_0RG1LA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1LA0LC_0RF---_0LG1RA_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_1LE1RD_0RA0RF_1LC1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RB_1RE1LD_0LA0LF_1RC1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_12 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LA_1RE0RB_1LF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RA_1LE0LB_1RF---_1RG1LF_1RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LD0LC_0RE1RF_1LE1RD_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1RD0RC_0LE1LF_1RE1LD_0LB0RA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_14 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_1LF1RE_1LA0RD_1RF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RA1RA_1RF1LE_1RA0LD_1LF0LG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_15 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RE_0LA0LE_1LA1RC_1LD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LE_0RA0RE_1RA1LC_1RD1LG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_16 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1LC1RE_1LF1RB_0LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_1RC1LE_1RF1LB_0RC1RF_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_17 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_0LA0RE_1LD1RD_0RG0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_0RA0LE_1RD1LD_0LG0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_18 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD---_0LA0LF_1LF0LD_1RG1LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD---_0RA0RF_1RF0RD_1LG1RE_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RG_1RE1RG_1LA0LE_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LG_1LE1LG_1RA0RE_1LB0LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6515_20 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LG0RD_1LE0RC_1RB0LA_---0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RF_1RG0LD_1RE0LC_1LB0RA_---0RC_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_21 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD0RE_1RE0LD_0LA0RC_1RC1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD0LE_1LE0RD_0RA0LC_1LC1RG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_22 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1LB_0RE1RA_1LB0RA_0RB0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD1RB_0LE1LA_1RB0LA_0LB0LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_23 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0LF_1RE0LE_1LE1LF_0RB---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0RF_1LE0RE_1RE1RF_0LB---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6515_24 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LB1RD_---0RE_1RC0LF_1RB0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RB1LD_---0LE_1LC0RF_1LB0RA_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
