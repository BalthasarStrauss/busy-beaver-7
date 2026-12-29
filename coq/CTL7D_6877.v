(* CTL7D_6877.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6877) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_00 : ~halts (TM_from_str "1RB0RE_0RC0LA_0LD0RD_1LA0LF_1RG1LF_1LC---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_0RD0LD_1RA0RF_1LG1RF_1RC---_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_0LD0RD_1LE0LG_1RF1LC_1RB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_0RD0LD_1RE0RG_1LF1RC_1LB0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_02 : ~halts (TM_from_str "1RB0RE_0RC0LC_0LD0RD_1LE0LG_1RF1LC_1RB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_0RD0LD_1RE0RG_1LF1RC_1LB0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_0RD1LG_1LD0LE_0LF0LG_1RA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_0LD1RG_1RD0RE_0RF0RG_1LA---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD1RB_0LE1RC_1LF1LE_0LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0LD1LB_0RE1LC_1RF1RE_0RG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_05 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD1RE_1RE---_1RF1RA_1LG0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1LD1LE_1LE---_1LF1LA_1RG0RG_1RA1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6877_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_0LE0RG_1RF0LF_1RG1LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_0RE0LG_1LF0RF_1LG1RC_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_07 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_0LC0LB_1RC1RF_0LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LA0RD_0RC0RB_1LC1LF_0RG---_1LE0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6877_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LB0LD_1RE1LC_1RF---_1RG0RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RB0RD_1LE1RC_1LF---_1LG0LF_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_09 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RE0LD_0RB0LB_1RD1RF_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LE0RD_0LB0RB_1LD1LF_0LG0LD_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LB_1LC1RA_0LC0RF_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RB_1RC1LA_0RC0LF_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LB_1RA0LC_0LC0RF_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RB_1LA0RC_0RC0LF_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LG1RD_1RA1LD_0RC1LF_0LB0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RG1LD_1LA1RD_0LC1RF_0RB0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LA0RD_0RG1RE_1LB0RC_0LE1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RA0LD_0LG1LE_1RB0LC_0RE1RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_14 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RA1LD_1RA0LF_1LE0LD_0LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0LA1RD_1LA0RF_1RE0RD_0RC1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_15 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LB1LD_1RA1RB_0LD1LD_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RB1RD_1LA1LB_0RD1RD_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6877_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RF0RG_1RD1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LA0RC_1LF0LG_1LD1RA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_17 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_---0LF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_---0RF_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_18 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1LA_1LD0RB_---0LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RA1RA_1RD0LB_---0RF_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6877_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0RD_1LA0RB_0LE1LF_0LG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0LD_1RA0LB_0RE1RF_0RG0RF_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_20 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LD_1LE0LC_1RA0RF_0RA---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RD_1RE0RC_1LA0LF_0LA---_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6877_21 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LC_1RE0LC_1RC0RF_1RG0RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RC_1LE0RC_1LC0LF_1LG0LF_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6877_22 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD0RA_0LF0RE_1LF---_1RG0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD0LA_0RF0LE_1RF---_1LG0RC_1LF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_23 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD0RA_0LF1RE_1LF---_1RG0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD0LA_0RF1LE_1RF---_1LG0RC_1LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6877_24 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD0LG_1LD1LE_1RA1RF_---0LC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1LD0RG_1RD1RE_1LA1LF_---0RC_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
