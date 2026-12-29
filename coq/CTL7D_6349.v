(* CTL7D_6349.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6349) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_00 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0RA_1LE0LA_1LF---_1LD0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RF_0LD0LA_1RE0RA_1RF---_1RD0RG_0RA1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6349_01 : ~halts (TM_from_str "1RB0RB_0RC0RB_0RD1LG_1LE1RE_0LE1RF_1RC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_0LD1RG_1RE1LE_0RE1LF_1LC---_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LA1LD_0RA0LE_0LA1RF_0RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RA1RD_0LA0RE_0RA1LF_0LG1LC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_04 : ~halts (TM_from_str "1RB0RD_0RC1LA_0RD1LG_0RE0RB_1LF1RC_0LF1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_0LD1RG_0LE0LB_1RF1LC_0RF1LE_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RA0LB_0RE---_1LF0RF_0LG1RC_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_0LA0RB_0LE---_1RF0LF_0RG1LC_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6349_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_0RB1LF_1RA0RB_1LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_0LB1RF_1LA0LB_1RA0RG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LE0RA_1LC1RF_0LA0LC_1RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RE0LA_1RC1LF_0RA0RC_1LG1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_08 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_09 : ~halts (TM_from_str "1RB0RE_0RC1LG_0RD---_1RE0RD_1LF0LG_0LF0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0LD---_1LE0LD_1RF0RG_0RF0LA_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_10 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD1LG_1LF0RE_0RF1RE_1LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD1RG_1RF0LE_0LF1LE_1RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_1RF0LE_1LF0LG_1RB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_1LF0RE_1RF0RG_1LB1RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_12 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD1RE_1LB0LD_0RA0LG_1LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD1LE_1RB0RD_0LA0RG_1RG1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6349_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB0RE_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB0LE_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RA1LE_1LF0LC_1LA0RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LA1RE_1RF0RC_1RA0LG_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LA1LD_0RE0LC_---1RA_1RA1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0RA1RD_0LE0RC_---1LA_1LA1LG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_16 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RA_1LE1LD_0RA0LE_1RG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD1LA_1RE1RD_0LA0RE_1LG1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_17 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LB_1LG1LE_0LE1RA_0RB0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RB_1RG1RE_0RE1LA_0LB0LF_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_18 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_0RG1LE_1RA0LB_0RD1RA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD---_0LG1RE_1LA0RB_0LD1LA_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_19 : ~halts (TM_from_str "1RB0RG_0RC0RG_1RD0RB_1LE1RC_0RD0LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1LD0LB_1RE1LC_0LD0RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6349_20 : ~halts (TM_from_str "1RB0RG_0RC1LA_0RD1LG_1LE1RF_0LE1RF_1RC---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0LD1RG_1RE1LF_0RE1LF_1LC---_1RG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6349_21 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RG_1LE---_0RB0LF_1LF1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD1LG_1RE---_0LB0RF_1RF1RA_1RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_22 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0LE1LF_0RG1LF_0LA---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0RE1RF_0LG1RF_0RA---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LB0LD_1RD1RA_1LF0RE_1LC---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RB0RD_1LD1LA_1RF0LE_1RC---_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6349_24 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD0LC_0LE1LC_0RF---_0RG1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1RD0RC_0RE1RC_0LF---_0LG1LF_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
