(* CTL7D_1901.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1901) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_1LC1LD_0RG1RF_0RA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA0RD_1RC1RD_0LG1LF_0LA1LB_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0RD_1LA1LD_1RA0RC_1RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA0LD_1RA1RD_1LA0LC_1LG0RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1RB0RF_0RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1LB0LF_0LG1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_0RB1LG_1LF0RC_0RB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_0LB1RG_1RF0LC_0LB0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_0RG0LA_0RA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_0LG0RA_0LA0LB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_0RG0RA_0LF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_0LG0LA_0RF0LB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_0RG0RA_0RA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_0LG0LA_0LA0LB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_0RG0RA_1LB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_0LG0LA_1RB0LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_0RG0RA_1LB0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_0LG0LA_1RB0LB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_1RG0LA_0RA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_1LG0RA_0LA0LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_1RG0RA_1LB0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_1LG0LA_1RB0LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1RC1RG_0RF---_0RA1LD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1LC1LG_0LF---_0LA1RD_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_0LE0RG_1LA0LD_1LE1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RC_0RE0LG_1RA0RD_1RE1LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LD_1RA0LC_0RB0LE_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RD_1LA0RC_0LB0RE_1LG0LD_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LD_1RA0LC_0RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RD_1LA0RC_0LB0RE_1LG0LD_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_15 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LB_0RB0LC_1RG1LA_---0RB_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RB_0LB0RC_1LG1RA_---0LB_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_16 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_0RB0LD_---0RA_1RG1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_0LB0RD_---0LA_1LG1LF_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1901_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RB0LD_0RA0RA_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LB0RD_0LA0LA_1LA0LG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1901_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RB0LD_0RA0RA_1RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LB0RD_0LA0LA_1LA1LG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1901_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RB0LD_1LB0RA_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LB0RD_1RB0LA_1LA0LG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_0RG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_0LG0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_1RG0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_1LG0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1901_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_1RG1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_1LG1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LF0LD_1RA0LC_0RD---_1RG0LD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RF0RD_1LA0RC_0LD---_1LG0RD_0RB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1901_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LF0LD_1RA0LC_0RD---_1RG0LD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RF0RD_1LA0RC_0LD---_1LG0RD_0LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
