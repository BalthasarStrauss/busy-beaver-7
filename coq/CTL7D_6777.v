(* CTL7D_6777.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6777) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RE_0LC1LF_1LC0RE_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LE_0RC1RF_1RC0LE_0RG---_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LG_0LD1LE_1LF0LE_1LA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD0RG_0RD1RE_1RF0RE_1RA---_1RA0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_02 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RE_1LA0LB_1RF---_1RB1RG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LE_1RA0RB_1LF---_1LB1LG_0LC1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_03 : ~halts (TM_from_str "1RB0RB_1LB0LC_1RD1RC_1RE0RG_0LA0RF_1RD0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1LD1LC_1LE0LG_0RA0LF_1LD0LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_04 : ~halts (TM_from_str "1RB0RB_1LC0LC_1RD1RA_0RF1LE_1LE1LA_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1LD1LA_0LF1RE_1RE1RA_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_05 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RD1RA_---0RE_0RF0LF_1LF1LA_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0LD1LA_---0LE_0LF0RF_1RF1RA_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0RB0LC_1RF0RD_1RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LE0RD_0LB0RC_1LF0LD_1LG---_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6777_07 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1LE0LF_0RA0LE_---1LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1RE0RF_0LA0RE_---1RG_1LG1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_08 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1LB_0RA0LE_---1LF_1LG1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD1RB_0LA0RE_---1RF_1RG1LD_1LA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RA0LD_1LE0LE_0RA0LE_1LF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LA0RD_1RE0RE_0LA0RE_1RF1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_10 : ~halts (TM_from_str "1RB0RB_1RC0LA_0RD0RA_1LE0LB_0LF1LA_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_0LD0LA_1RE0RB_0RF1RA_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_11 : ~halts (TM_from_str "1RB0RB_1RC0LB_0RD1RA_0RE---_1RF0LF_1LG1LE_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_0LD1LA_0LE---_1LF0RF_1RG1RE_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_12 : ~halts (TM_from_str "1RB0RB_1RC0RF_1RD1RA_1RE1RD_1LE1LC_0RE0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1LD1LA_1LE1LD_1RE1RC_0LE0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_13 : ~halts (TM_from_str "1RB0RB_1RC0RG_0LD0RA_1RE0RE_1LE0LF_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_0RD0LA_1LE0LE_1RE0RF_1LB1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_---0LE_1RG0LF_1LG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_---0RE_1LG0RF_1RG0RC_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_15 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD0RE_1LE0RA_0LF0LD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD0LE_1RE0LA_0RF0RD_1LA1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_16 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD1RG_1LE0RA_0LF0LD_1RA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD1LG_1RE0LA_0RF0RD_1LA0RD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_17 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RF0LD_1LE1LA_1LA1LC_1RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_0LF0RD_1RE1RA_1RA1RC_1LG1LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_18 : ~halts (TM_from_str "1RB0RC_0LC1RF_1LE1LD_1RA0RG_0RB0LE_1RC1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1RE1RD_1LA0LG_0LB0RE_1LC1LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_19 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD1RG_0RE0LE_1LE1LA_1RB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD1LG_0LE0RE_1RE1RA_1LB1LA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_20 : ~halts (TM_from_str "1RB0RC_0RC0RF_0RD0RG_0RE0LE_1LE1LA_0LA1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0LD0LG_0LE0RE_1RE1RA_0RA1RD_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6777_21 : ~halts (TM_from_str "1RB0RC_0RC1LD_1RD1RA_1LE1RG_1LB1LF_0LE1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_1LD1LA_1RE1LG_1RB1RF_0RE1RE_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_22 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RG_0RE0LE_1LF1LA_1LE0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1LG_0LE0RE_1RF1RA_1RE0RA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_23 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE0RA_0LB1RD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE0LA_0RB1LD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6777_24 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LF0RD_1LE1LA_0LC---_0LG0LC_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RF0LD_1RE1RA_0RC---_0RG0RC_0RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
