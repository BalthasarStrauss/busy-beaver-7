(* CTL7D_5202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5202_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1LE1RA_1LF---_1RD1LG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_1RE1LA_1RF---_1LD1RG_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LE0LD_0LB0LE_1RF1LF_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RE0RD_0RB0RE_1LF1RF_1LA0RC_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE1LD_1LC0LC_0RA0LC_0RG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE1RD_1RC0RC_0LA0RC_0LG0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LE1LD_1LC0RA_0LF0LG_0RA1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RE1RD_1RC0LA_0RF0RG_0LA1LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB1LD_0LC0LD_1RG0RA_0RB---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB1RD_0RC0RD_1LG0LA_0LB---_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD1RB_1RE1LD_1RA1LB_0RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RD1LB_1LE1RD_1LA1RB_0LG0LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_0RE0LB_0LF1RA_1LG0RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD---_0LE0RB_0RF1LA_1RG0LA_1RD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RD_1RA1LE_0LB1LB_1RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LD_1LA1RE_0RB1RB_1LC0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RA_1LE0LB_1RA1LB_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LA_1RE0RB_1LA1RB_1LB0LG_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA0LF_0LD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA0RF_0RD0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA0LF_0LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA0RF_0RD0LG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5202_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LA_1RA0LE_0LC0LE_0RA1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RA_1LA0RE_0RC0RE_0LA1LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_12 : ~halts (TM_from_str "1RB0RG_0LB1LC_0RD1LF_1RB0LE_1LD1RA_1RE0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1RC_0LD1RF_1LB0RE_1RD1LA_1LE0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5202_13 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0RC_1LE0RE_0LF0LE_1RA0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LD0LC_1RE0LE_0RF0RE_1LA0LB_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_14 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LA_0LE1LB_1RF0LA_1RC0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD1RA_0RE1RB_1LF0RA_1LC0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5202_15 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD---_1RD1LE_1RA0LF_1LA0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD---_1LD1RE_1LA0RF_1RA0RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_16 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD0RD_0LE0LG_1RA0RF_1LC---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0RD0LD_0RE0RG_1LA0LF_1RC---_1RA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_17 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD1RA_0LE0LG_1RA0RF_1LC---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0RD1LA_0RE0RG_1LA0LF_1RC---_1RA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_18 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RD1LB_0LA1RE_---1RF_1RC0RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0LD1RB_0RA1LE_---1LF_1LC0LA_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_19 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0LC_0LE0RF_0RG0LB_0RD1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0RC_0RE0LF_0LG0RB_0LD1LC_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LD_1LE---_1LF1RF_0LG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RD_1RE---_1RF1LF_0RG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1LD_0LE1LE_1LB1LE_1RB---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1RD_0RE1RE_1RB1RE_1LB---_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5202_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1LD_0LE1RD_1LB1LE_1RB---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1RD_0RE1LD_1RB1RE_1LB---_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5202_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB1LD_0LE---_0LF1LE_1LC1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB1RD_0RE---_0RF1RE_1RC1RG_0LC0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5202_24 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LB_1LE0LC_1RF0RF_0RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD0RB_1RE0RC_1LF0LF_0LD0LA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
