(* CTL7D_6485.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6485) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_00 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0RE_1LD0LA_---1RF_0LA1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_0LD0LE_1RD0RA_---1LF_0RA1RA_1RG0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6485_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LB1LB_1LF1RA_0LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RB1RB_1RF1LA_0RG---_1LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_03 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD0LF_---1RE_0RF1LA_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD0RF_---1LE_0LF1RA_1RG0LA_1RB0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6485_04 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1LA_0LD1RE_1RF---_0RB0RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD1RA_0RD1LE_1LF---_0LB0LF_1RF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_05 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0RE---_0RF0RE_0RB0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RC1LA_0LE---_0LF0LE_0LB0RG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_06 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LD_1RE0LB_1RC0RF_1RG1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RD_1LE0RB_1LC0LF_1LG1LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_07 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA---_0RG1LE_0LE1RA_1LF0RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA---_0LG1RE_0RE1LA_1RF0LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_08 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LE_0RF0LE_1RF0LC_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RE_0LF0RE_1LF0RC_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LC_1RD1LE_0LF0RA_1LB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RC_1LD1RE_0RF0LA_1RB0RG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LC_1RD1LE_0LF0RA_1LB1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RC_1LD1RE_0RF0LA_1RB1RG_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LC_1RD1LE_0LF0RA_1LB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RC_1LD1RE_0RF0LA_1RB1RG_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_12 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_0RF---_0LD0LD_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LA0RD_1LC0RG_0LF---_0RD0RD_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE0LD_1LC1LD_1LA1RE_0RD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE0RD_1RC1RD_1RA1LE_0LD1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA1LD_0LE0LC_1LA1LG_1RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA1RD_0RE0RC_1RA1RG_1LG1LB_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_15 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0LD_1LE0LD_1RA1LG_1RE1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0RD_1RE0RD_1LA1RG_1LE1RF_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_16 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LG_0LE1LE_1RC0LF_1LA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1RG_0RE1RE_1LC0RF_1RA1RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_17 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1LE_0LD1RA_1LF---_1LG0RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1RE_0RD1LA_1RF---_1RG0LB_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_18 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1LB1RD_1LA0LG_1RD1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RE0RD_1RB1LD_1RA0RG_1LD1LB_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LE0LD_1LB1RD_1RF0LF_0LA---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0RE0RD_1RB1LD_1LF0RF_0RA---_1LD1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_21 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_22 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_1RA0LE_1LA1LG_1RB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_1LA0RE_1RA1RG_1LB0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6485_23 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_1RA0LE_1LA1LG_1RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_1LA0RE_1RA1RG_1LB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6485_24 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RA1LC_0RE1RD_1RF1RG_0RA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LE1LD_1LF1LG_0LA---_1LB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
