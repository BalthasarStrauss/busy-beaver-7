(* CTL7D_6888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0LE_1LE0LF_1RA0LF_1LD1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0RE_1RE0RF_1LA0RF_1RD1RC_0LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6888_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_1LD1LE_0RC0LF_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD0RF_1RD1RE_0LC0RF_1LA0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LC_1LE0RG_0RF1RC_---1RD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0RC_1RE0LG_0LF1LC_---1LD_1LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_03 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD0RB_0RE1LF_1LB1RA_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD0LB_0LE1RF_1RB1LA_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RG0RD_1RE1LE_1LA1LF_1LD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LG0LD_1LE1RE_1RA1RF_1RD0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1RE0LF_1RC1LD_0LG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_1LE0RF_1LC1RD_0RG0RB_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1LA0RE_1RF1RA_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1RA0LE_1LF1LA_0LA1LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0RA1RF_1LC1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0LA1LF_1RC1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LG1LD_0RB0LF_1RB0RB_---0LE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RG1RD_0LB0RF_1LB0LB_---0RE_1LE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1RE0LC_0RD1RG_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1LE0RC_0LD1LG_1RA0RF_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF0LD_1LE0LC_0RA0LA_1LE1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF0RD_1RE0RC_0LA0RA_1RE1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1LF_0RE---_1RF0RA_1LG0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD1RF_0LE---_1LF0LA_1RG0RG_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_12 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_0LF1RE_1LF---_1RG0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0RD0LA_0RF1LE_1RF---_1LG0RC_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_13 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD1LA_1LC1LA_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD1RA_1RC1RA_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_14 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG0LD_1RA1RE_1LF---_1RD0LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG0RD_1LA1LE_1RF---_1LD0RF_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_15 : ~halts (TM_from_str "1RB1RF_0RC0LC_0LD0RD_1LE0LG_0RF1LC_0LB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_0RD0LD_1RE0RG_0LF1RC_0RB1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_16 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_17 : ~halts (TM_from_str "1RB1RF_0RC0RB_1RD0RA_1RE---_1LF0LG_1RC1LE_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1LD0LA_1LE---_1RF0RG_1LC1RE_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_18 : ~halts (TM_from_str "1RB1RF_0RC1LA_0RD0RE_1LD0LE_0LF1RC_1RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_0LD0LE_1RD0RE_0RF1LC_1LG1RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_19 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE1LD_0LC1LC_0RA1LB_1RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE1RD_0RC1RC_0LA1RB_1LG0RG_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_20 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE0RD_0RG1LB_0RA1RA_1LD0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LE0LD_0LG1RB_0LA1LA_1RD0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_21 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LA0LD_1RE---_0RE0RF_1LG1LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RA0RD_1LE---_0LE0LF_1RG1RA_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6888_22 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE0LD_1RE1LC_1LA0RG_0RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE0RD_1LE1RC_1RA0LG_0LB1LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_0LC1LE_0RB0RC_0RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LA0RD_0RC1RE_0LB0LC_0LG---_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6888_24 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LC_1LE0LB_1RF---_0RA1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RC_1RE0RB_1LF---_0LA1LG_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
