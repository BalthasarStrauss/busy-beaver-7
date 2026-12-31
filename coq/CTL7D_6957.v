(* CTL7D_6957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_00 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RA1LB_0LE0RG_1LF0LB_0RB---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LA1RB_0RE0LG_1RF0RB_0LB---_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1RG1LE_1LA0RF_1RE1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1LG1RE_1RA0LF_1LE1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LD_0LE0RE_1LA0LF_1LD---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RD_0RE0LE_1RA0RF_1RD---_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6957_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LB_0RA0LA_0LD1RC_1RG---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RB_0LA0RA_0RD1LC_1LG---_1LC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RG0LA_1LB0LE_---0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LG0RA_1RB0RE_---0LA_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD---_0RE1RD_0RF0RA_0RG0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD---_0LE1LD_0LF0LA_0LG0RG_1RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LD_1LE0RB_0RG0LA_1LA---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RD_1RE0LB_0LG0RA_1RA---_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_07 : ~halts (TM_from_str "1RB1LF_0RC0RA_0RD1RC_1RE0LF_0LA1RG_1LE0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_0LD1LC_1LE0RF_0RA1LG_1RE0LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RD_1LE0LG_1LA1LE_0LE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LD_1RE0RG_1RA1RE_0RE1RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LA_1LA0LD_0RE1RD_0LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RA_1RA0RD_0LE1LD_0RG---_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_11 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6957_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LA_1LA0LD_1RF---_0LB1RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RA_1RA0RD_1LF---_0RB1LD_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_13 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LC1LD_0RE1LB_0LA1RE_---0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RC1RD_0LE1RB_0RA1LE_---0RG_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_14 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD1RE_1LA0LE_0RF0LG_---0RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0RC_1LD1LE_1RA0RE_0LF0RG_---0LG_0LB1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_15 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RE_0RA0RB_1LB0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LE_0LA0LB_1RB0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_16 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA0RD_1RE1LD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA0LD_1LE1RD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_17 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RB0LD_1RE0LF_0RC0RA_1LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LB0RD_1LE0RF_0LC0LA_1RG1RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6957_18 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RB_1RF0LE_1RG0LD_0RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LB_1LF0RE_1LG0RD_0LC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_19 : ~halts (TM_from_str "1RB1RB_1LA1RC_1LD0LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1LC_1RD0RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6957_20 : ~halts (TM_from_str "1RB1RB_1LC1RA_0RD0LC_0LB1RE_1LD0RF_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_0LD0RC_0RB1LE_1RD0LF_0LE0LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6957_21 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LF_0RE0LF_1LE1LC_1RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD0RF_0LE0RF_1RE1RC_1LA0RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6957_22 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RE1LD_0RB0RG_1RA0RF_0RC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LE1RD_0LB0LG_1LA0LF_0LC---_1RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_23 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LC1LA_---0RE_0RF0LE_0RG1RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RC1RA_---0LE_0LF0RE_0LG1LA_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6957_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RE_1LE1RA_1LF1RE_0LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0LE_1RE1LA_1RF1LE_0RG0RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
