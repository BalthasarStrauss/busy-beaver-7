(* CTL7D_7004.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7004) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RC_1LE1RD_1RA0LA_---0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LC_1RE1LD_1LA0RA_---0LG_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_01 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA1LG_0LF0RE_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA1RG_0RF0LE_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7004_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LG_1RD0RE_0LB0RE_1LB---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RG_1LD0LE_0RB0LE_1RB---_1RE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_03 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0LC1LE_1LF1RG_0LA0RE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_0RC1RE_1RF1LG_0RA0LE_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_0LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_0RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_0LG0LB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_0RG0RB_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_06 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0RE_1RA0RF_1LC0RB_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0LE_1LA0LF_1RC0LB_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_0RE1LG_0LF0RF_1LC1LB_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_0LE1RG_0RF0LF_1RC1RB_0RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RE_1LE0RA_---0LF_1RB1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LE_1RE0LA_---0RF_1LB1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_09 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LD0RD_1RC0LE_0LA---_1LB0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RD0LD_1LC0RE_0RA---_1RB0RG_1RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_10 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RE1LD_0LC1RG_1RF0RB_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_1LE1RD_0RC1LG_1LF0LB_---0LG_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7004_11 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RE0LD_1RE1LC_1RA0RG_0RB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_1LE0RD_1LE1RC_1LA0LG_0LB1LF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LA_0LE0RE_1LA0LF_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RA_0RE0LE_1RA0RF_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7004_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE1RF_0LF0LG_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE1LF_0RF0RG_1RG---_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7004_14 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_0RA0LE_1LB1LE_---0LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_0LA0RE_1RB1RE_---0RG_1LD0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_15 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LC1LD_0RA1LB_---0LF_0LG1LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RC1RD_0LA1RB_---0RF_0RG1RF_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_16 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF0RE_0RG0RF_0RB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF0LE_0LG0LF_0LB0RE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7004_17 : ~halts (TM_from_str "1RB1RB_0LC1LB_0LE1RD_1LC0RD_0RE1LF_1RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1RB_0RE1LD_1RC0LD_0LE1RF_1LA1RG_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_18 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RB0LC_0LA0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LB0RC_0RA0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_19 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD1RF_1RE0LA_1LE1LC_---0RB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD1LF_1LE0RA_1RE1RC_---0LB_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_20 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD0RA_0RE---_1RF1RB_1LG0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1LD0LA_0LE---_1LF1LB_1RG0RG_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_21 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LE_1LC1RA_0RD0LF_0RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RE_1RC1LA_0LD0RF_0LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7004_22 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RG1LD_1RE0LE_0LG1LF_---1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LG1RD_1LE0RE_0RG1RF_---1LA_0RC1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_23 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0LE1RE_0RG1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0RE1LE_0LG1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7004_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD1LA_1RE0RE_1LA0RF_1LG0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD1RA_1LE0LE_1RA0LF_1RG0RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
