(* CTL7D_6857.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6857) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG0LD_1RA1RE_1LF---_1RD0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG0RD_1LA1LE_1RF---_1LD0RF_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE1LC_1RA1LF_0LG0RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE1RC_1LA1RF_0RG0LA_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_02 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0LD_0LE0LA_1RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD0RD_0RE0RA_1LF1RD_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LA_1LF0LB_1RD0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RA_1RF0RB_1LD0RG_1RF1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_04 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RC_1RE0LE_1RA1LE_---1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD1LC_1LE0RE_1LA1RE_---1LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_05 : ~halts (TM_from_str "1RB1RF_0RC0RF_0RD1LE_0LE---_1LF0RA_1RG0LC_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_0LD1RE_0RE---_1RF0LA_1LG0RC_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_06 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LG_1LE0LD_1RF---_0RF1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_1RD1RG_1RE0RD_1LF---_0LF1LA_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_07 : ~halts (TM_from_str "1RB1RF_1LC0LE_---1LD_1LE1RG_1RF1LB_0RA1LB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_---1RD_1RE1LG_1LF1RB_0LA1RB_1RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LC0LC_1RA0LE_1RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_1RC0RC_1LA0RE_1LA1LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RF0LD_0LE0LC_0LF1RB_1RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LF0RD_0RE0RC_0RF1LB_1LA1LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_0RG1RE_0RE1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_0LG1LE_0LE1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6857_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0LB_1RD0LB_0RG0RA_0RA0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD0RB_1LD0RB_0LG0LA_0LA0LE_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_1LE1LA_1RA0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_1RE1RA_1LA0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_14 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RA0LD_1LE1LB_0LB---_1RG0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LA0RD_1RE1RB_0RB---_1LG0LG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_15 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LC1LA_0RE1RD_0RF0RG_0RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RC1RA_0LE1LD_0LF0LG_0LC0RB_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_16 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RE0LF_1RA1RA_0LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LE0RF_1LA1LA_0RG0LB_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_17 : ~halts (TM_from_str "1RB1RF_1RC0LA_0RD1LG_0LE0RE_1LB0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_0LD1RG_0RE0LE_1RB0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_18 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_0RE1RG_1LF1LB_0LB1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_0LE1LG_1RF1RB_0RB1LF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_19 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LD_1LE1LC_0RA0LG_1RA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RD_1RE1RC_0LA0RG_1LA0LB_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6857_20 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RB_1LB0LD_1RA0LB_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0LB_1RB0RD_1LA0RB_0LA1LG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_21 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RE_1LF1LE_1LF0LD_0RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LE_1RF1RE_1RF0RD_0LB1LG_---1LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_22 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LF_1LE1LD_1RA0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RF_1RE1RD_1LA0RC_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_23 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LF_1LE1LD_1RA0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RF_1RE1RD_1LA0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6857_24 : ~halts (TM_from_str "1RB1RG_0LC0LE_0RD1LD_1LA0LB_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0LD1RD_1RA0RB_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
