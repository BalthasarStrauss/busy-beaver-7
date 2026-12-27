(* CTL7D_4997.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4997) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_00 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LD_0RE0LC_1RA0LF_0LE1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RD_0LE0RC_1LA0RF_0RE1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD1LC_0RE0LG_1RA0LF_1RD0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD1RC_0LE0RG_1LA0RF_1LD0LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_02 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RA_1LE0LD_0LF0LG_1RF0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LA_1RE0RD_0RF0RG_1LF0LB_0RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1LF_1LE1RG_1LC0LE_---0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0LD1RF_1RE1LG_1RC0RE_---0RD_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1LF_1LE1RG_1LC0LE_---0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0LD1RF_1RE1LG_1RC0RE_---0RD_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RA_1LE0RA_---0LF_0LG0LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0LA_1RE0LA_---0RF_0RG0RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_06 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD1RA_1RE0LD_1RF---_1LG0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_1RD1LA_1LE0RD_1LF---_1RG0LB_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_07 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD1RA_1RE0LD_1RF---_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_1RD1LA_1LE0RD_1LF---_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_08 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LG0RD_1LE1RC_1LF0LC_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_0RG0LD_1RE1LC_1RF0RC_1RA0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_09 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD1LC_1RA0RE_0RF0LF_1RG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD1RC_1LA0LE_0LF0RF_1LG1LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LF_1LE0RG_1LF1RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0RF_1RE0LG_1RF1LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4997_11 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_1LC0RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_1RC0LG_1RF0LE_0RF0RA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4997_12 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_1LC1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_1RC1LG_1RF0LE_0RF0RA_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_13 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD---_1LE1LA_0LG0RF_1RA0RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD---_1RE1RA_0RG0LF_1LA0LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_14 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD1RF_1LE---_0LG0RF_1RA0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_0RD1LF_1RE---_0RG0LF_1LA0LD_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_15 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD0RD_1LE1RB_0LF1LF_1LA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0RD0LD_1RE1LB_0RF1RF_1RA0LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_16 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RG_1LE1RD_0LF0LG_1RD---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LG_1RE1LD_0RF0RG_1LD---_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_17 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD1RG_1LE1LE_0LF0LE_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD1LG_1RE1RE_0RF0RE_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_18 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LB_1RA0LC_1RG1RF_1LG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RD0RB_1LA0RC_1LG1LF_1RG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_19 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1RA1LB_0RG1RF_0RC1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_1LA1RB_0LG1LF_0LC1RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4997_20 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA0LB_1LF0RE_1RA---_0LG0LF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA0RB_1RF0LE_1LA---_0RG0RF_0LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4997_21 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA0LB_1LF0RE_1RA---_1LG0LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA0RB_1RF0LE_1LA---_1RG0RF_1RA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4997_22 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0LD_0LB0RA_1RC0RF_0LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0RD_0RB0LA_1LC0LF_0RA0LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4997_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0RD_0LB1LD_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0LD_0RB1RD_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4997_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RA1RE_1RA---_1LG0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LA1LE_1LA---_1RG0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
