(* CTL7D_6730.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6730) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6730_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LA0RB_0RG0LD_1RE---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RC_1RA0LB_0LG0RD_1LE---_1LA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LB_1RE---_1LF1LE_1LA1RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1RB_1LE---_1RF1RE_1RA1LF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RE_1LA0LB_0RF0LE_0LD1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LE_1RA0RB_0LF0RE_0RD1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6730_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RE_1LE0LF_1LA0LE_0RF0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0LE_1RE0RF_1RA0RE_0LF0LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RF_1LG1LE_1LB0LA_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RB0LF_1RG1RE_1RB0RA_1LA0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6730_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RE_1RE1RC_1LB0RD_0LG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LE_1LE1LC_1RB0LD_0RG1RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_1RF1LE_1LF1LD_1RA0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_1LF1RE_1RF1RD_1LA0LG_0LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_07 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD1RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6730_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_1RE0RD_1LF0LC_1LA1LE_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD---_1LE0LD_1RF0RC_1RA1RE_1RF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6730_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LF_1RE0RF_1LA0RC_0RA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1RF_1LE0LF_1RA0LC_0LA0RB_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6730_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LG_1RE0RA_1LF1RC_1LA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RG_1LE0LA_1RF1LC_1RA0RA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6730_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB1RF_0RG0LF_1LG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB1LF_0LG0RF_1RG---_1RB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_0RE0RC_1LB1RE_0RE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_0LE0LC_1RB1LE_0LE0RG_0RC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_0RE0RC_1LB1RE_0RE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_0LE0LC_1RB1LE_0LE0RG_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6730_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LE0RD_0RB0RC_1LA1RD_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RE0LD_0LB0LC_1RA1LD_1RG---_1RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD0LD_1LE0RF_1LC1RC_1RE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LD0RD_1RE0LF_1RC1LC_1LE1LA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_16 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE0LA_1RF1RF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE0RA_1LF1LF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_17 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE0LD_1RF1LC_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE0RD_1LF1RC_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_18 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1RE_1RF0LD_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1LE_1LF0RD_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_19 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LC_1LA1RD_1LE0RB_---0RG_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RD0RC_1RA1LD_1RE0LB_---0LG_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_20 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LG_0RE0RG_1LF1RB_1LC1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RG_0LE0LG_1RF1LB_1RC1LB_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_21 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RD_1LE0LG_1RA1LC_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LD_1RE0RG_1LA1RC_1LA0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_22 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RG_0LE0LE_1LA1LF_0LA---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LG_0RE0RE_1RA1RF_0RA---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_23 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD0RE_1RE1LA_1LB0LC_0LG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD0LE_1LE1RA_1RB0RC_0RG0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6730_24 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_0RG1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_0LG1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
