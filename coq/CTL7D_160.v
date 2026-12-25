(* CTL7D_160.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 160) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_160_00 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD---_1RE0RE_1LF0LG_0LF0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0LD---_1LE0LE_1RF0RG_0RF0RE_1RA0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_160_01 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LB0LD_0RF0LE_0LD1LD_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_1RB0RD_0LF0RE_0RD1RD_1LA0LG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_02 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0LB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0RB---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA1LE_1LE1LC_0LC0LD_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA1RE_1RE1RC_0RC0RD_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_160_04 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1RB_1LE0RA_0RG0LF_1LE1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1LB_1RE0LA_0LG0RF_1RE1RD_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_05 : ~halts (TM_from_str "1RB1RE_0LC---_1RA1LD_1RE0LG_1RF0RD_1LG0RC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LA1RD_1LE0RG_1LF0LD_1RG0LC_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_06 : ~halts (TM_from_str "1RB1RE_0LC0LA_---0LD_1LE1LC_0LF0LB_1RF0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_---0RD_1RE1RC_0RF0RB_1LF0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_07 : ~halts (TM_from_str "1RB1RE_0LC0LC_1LD0LD_1RA1LC_0RB0RF_0RC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RC_1RD0RD_1LA1RC_0LB0LF_0LC0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_08 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD0LC_0RA1LG_0RF1RC_1RD---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_1RD0RC_0LA1RG_0LF1LC_1LD---_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_09 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_1LE0RA_0RF0LD_---1RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RC_1RE0LA_0LF0RD_---1LG_1RB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_10 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD0RB_1LA0RA_0RC1LF_---0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LD0LB_1RA0LA_0LC1RF_---0RG_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_11 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1LB_0RA1LG_0RF---_0RG1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1RB_0LA1RG_0LF---_0LG1LA_1LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD0LB_0RA1LG_0RF---_0RG1RF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD0RB_0LA1RG_0LF---_0LG1LF_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RD0LB_1LE1RD_0LF0LG_1RF0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_0LD0RB_1RE1LD_0RF0RG_1LF0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_160_14 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB1LA_1LC0RA_1LG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB1RA_1RC0LA_1RG1LA_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_15 : ~halts (TM_from_str "1RB1RE_0LC1RD_0RE1LD_1LB0LG_0RF---_1RA0RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_0LE1RD_1RB0RG_0LF---_1LA0LA_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_160_16 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LA0RC_0RE---_1RF0RF_1LG0LC_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_1RA0LC_0LE---_1LF0LF_1RG0RC_0RG0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_17 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0RA_1LE0LF_1LD1RC_0LG1LD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD0LA_1RE0RF_1RD1LC_0RG1RD_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_18 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0LD_1LE1RE_0RG0LF_1LD0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0RD_1RE1LE_0LG0RF_1RD0RC_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_19 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RA_1LE0RG_1RC0LF_0LE0LD_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LA_1RE0LG_1LC0RF_0RE0RD_1RD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_20 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD---_0LE0LG_1RF1LE_0RA0RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD---_0RE0RG_1LF1RE_0LA0LG_1RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_21 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD1RD_1LB0RG_1LF---_0LG0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD1LD_1RB0LG_1RF---_0RG0LB_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_22 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD1RD_1LB0RG_1LF---_0LG0RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD1LD_1RB0LG_1RF---_0RG0LB_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_160_23 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_160_24 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
