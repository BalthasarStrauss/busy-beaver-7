(* CTL7D_6799.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6799) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD1LD_1RE1LB_1LC1RF_1LF0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD1RD_1LE1RB_1RC1LF_1RF0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0LC1LE_1RF---_0LG0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RC1RA_0RC1RE_1LF---_0RG0LG_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6799_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF0RD_1RF0RE_1LC1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RF0LD_1LF0LE_1RC1LC_1RA1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6799_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD0RD_1RG0RE_1LF1RF_0LG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LD0LD_1LG0LE_1RF1LF_0RG---_1RA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA---_0LC1RF_1LB0RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA---_0RC1LF_1RB0LB_1RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_05 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LA0LD_1RE---_0RE1RF_1LF0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RA0RD_1LE---_0LE1LF_1RF0RC_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LD_0RE1LF_1RF---_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RD_0LE1RF_1LF---_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_07 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RF_0RE1RF_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LF_0LE1LF_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_08 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RF_0RE1RF_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LF_0LE1LF_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_09 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0LD_1RE---_0RF0RG_0RF1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_1RA0RD_1LE---_0LF0LG_0LF1LG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_10 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_0LE0LC_1RF---_0RF0RB_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_0RE0RC_1LF---_0LF0LB_1LD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_11 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_0RE1RF_0LG0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_0LE1LF_0RG0RC_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_12 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_0RB1RC_1RA1LF_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_0LB1LC_1LA1RF_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LE0RC_1RB0RF_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RE0LC_1LB0LF_---1LG_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0LE_1LE0LD_1RF1LA_1RD0RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0RE_1RE0RD_1LF1RA_1LD0LG_0LG0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_15 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LF_0LE---_0RE1RF_1RG0LB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RF_0RE---_0LE1LF_1LG0RB_1RB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_16 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0LE_1RE0LD_0RF1LA_---0RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0RE_1LE0RD_0LF1RA_---0LG_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6799_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LB0RG_0RE0LA_0RF1RF_1LF1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RB0LG_0LE0RA_0LF1LF_1RF1RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6799_18 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RB_1RG0LE_1LG1RF_1RB---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0LB_1LG0RE_1RG1LF_1LB---_0RA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6799_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD0RG_0RE1RE_1LE1LF_0RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD0LG_0LE1LE_1RE1RF_0LD0RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LF_0LE0LD_1RF---_0RF1LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RF_0RE0RD_1LF---_0LF1RA_1RF0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_21 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG1LD_0LE0LF_1RA0RC_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG1RD_0RE0RF_1LA0LC_0RA0RF_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6799_22 : ~halts (TM_from_str "1RB0LB_0LC1LF_0LE1LD_1LE0RF_0RF1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_0RE1RD_1RE0LF_0LF1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_23 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD---_1LE1RF_1RD1LA_1RG0LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD---_1RE1LF_1LD1RA_1LG0RA_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6799_24 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD---_0LE0RG_1RF0LE_1LA0RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD---_0RE0LG_1LF0RE_1RA0LG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
