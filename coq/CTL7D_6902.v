(* CTL7D_6902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1RD_0RB1RE_0RD1RC_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1LD_0LB1LE_0LD1LC_---1LC_1RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_0LC0LG_1RF0RF_0RA---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_0RC0RG_1LF0LF_0LA---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_02 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LF0RD_1RF1RE_1LE0LC_1RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RF0LD_1LF1LE_1RE0RC_1LA0LD_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_03 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RD_1RE0RE_1LA0RF_1LG1RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LD_1LE0LE_1RA0LF_1RG1LF_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD1RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0RG_1LE0LA_0LF---_0LG1LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0LG_1RE0RA_0RF---_0RG1RF_0LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_06 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1LD_0RE0LF_1LB0RC_---1LA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD1RD_0LE0RF_1RB0LC_---1RA_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_07 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RG_---0LE_1LE0LF_1LA0LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LG_---0RE_1RE0RF_1RA0RC_1LB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6902_08 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD---_0LE1RD_0RF1LE_0RA1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD---_0RE1LD_0LF1RE_0LA1LA_1LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_09 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RA1RD_1LB0RE_---0RF_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LA1LD_1RB0LE_---0LF_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6902_10 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RG_1LE1RD_0LF1LC_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_0RD1LG_1RE1LD_0RF1RC_1RG---_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_11 : ~halts (TM_from_str "1RB0RA_1LB1RC_1LD0RB_1RA0LE_1LF0RC_0LG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB1LC_1RD0LB_1LA0RE_1RF0LC_0RG1RE_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6902_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1LE1RF_0LF0LG_1LG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_1RE1LF_0RF0RG_1RG---_0LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1LE1LE_0LF---_1RG1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_0RD0RB_1RE1RE_0RF---_1LG1RB_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RE0LD_0LB0LF_1RG1RA_0LC1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0LE0RD_0RB0RF_1LG1LA_0RC1LC_1LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LG_1LF0RE_1LB---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_1RE0RG_1RF0LE_1RB---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_16 : ~halts (TM_from_str "1RB0RA_1RC0LA_0RD0LA_0LE0RE_1LF0LG_1RC1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_0LD0RA_0RE0LE_1RF0RG_1LC1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_17 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD0RD_0RA1LE_1LF0LE_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_0RD0LD_0LA1RE_1RF0RE_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_18 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0RA1LE_1LG0LF_1LC0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_0RD0LD_0LA1RE_1RG0RF_1RC0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_19 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LB0RA_1LB1LE_0RF1LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RB0LA_1RB1RE_0LF1RF_1RE1RG_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_20 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0LA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0RA1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_21 : ~halts (TM_from_str "1RB0RB_0LC0RC_0RG1LD_0LE0LF_0LF---_1LB0RD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_0LG1RD_0RE0RF_0RF---_1RB0LD_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6902_22 : ~halts (TM_from_str "1RB0RB_0RC1RC_1RD0RG_1LE1RA_1LF1LE_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LC_1LD0LG_1RE1LA_1RF1RE_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA1LD_1LB1RG_1RF0RB_1RA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA1RD_1RB1LG_1LF0LB_1LA---_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6902_24 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RE1LD_1LB1RG_1RF0RB_1RA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LE1RD_1RB1LG_1LF0LB_1LA---_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
