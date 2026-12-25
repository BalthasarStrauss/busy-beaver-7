(* CTL7D_1054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1054) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1054_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_0LA1RE_1RD1LA_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LB_0RA1LE_1LD1RA_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1054_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1LE1LD_1LF0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LB_1RE1RD_1RF0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RC_0LE0LC_1LA1LG_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LC_0RE0RC_1RA1RG_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1LG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1RG0LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LG0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LG0LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LE_0RE0LB_1LA0LG_1LE0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0RE_0LE0RB_1RA0RG_1RE0LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RA_1LA1LE_0LD0RF_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LA_1RA1RE_0RD0LF_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RA_1LA1LE_0LD0RF_1RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LA_1RA1RE_0RD0LF_1LG1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1054_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RB_0LA1RE_1RD1LA_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LB_0RA1LE_1LD1RA_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RB_1LE0LE_0LA1RE_0RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LB_1RE0RE_0RA1LE_0LA0LG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RD_1LA0RE_1RD0LF_0LD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LD_1RA0LE_1LD0RF_0RD1LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RG_1RE0LD_1LF1LC_0LA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LG_1LE0RD_1RF1RC_0RA1RA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1RG_1LE0LE_1RB0LD_1RA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1LG_1RE0RE_1LB0RD_1LA1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0LE_1RA1LC_0LD0LF_1RB1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0RE_1LA1RC_0RD0RF_1LB1RE_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LB0LE_1LB0LF_---0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LC_1RB0RE_1RB0RF_---0RB_1RE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RA_---1LE_1LC0LF_1LE0RA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LA_---1RE_1RC0RF_1RE0LA_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1054_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RA_0LF1RE_---0RF_1LC1LA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LA_0RF1LE_---0LF_1RC1RA_1LE0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RE_1LE0LD_0RF0LA_0RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LE_1RE0RD_0LF0RA_0LA1LF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_1LE1LA_1RF0LD_1RC0RD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD---_1RE1RA_1LF0RD_1LC0LD_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_20 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0LF_1RE0LA_1LA0RF_1RA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD0RF_1LE0RA_1RA0LF_1LA1LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RF_1LF0LE_1RD1RF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD0LF_1RF0RE_1LD1LF_1RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD1RE_0LA1LA_---1RF_1LB1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD1LE_0RA1RA_---1LF_1RB1LG_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1054_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1054_24 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1LE0LA_0LF1RF_1LA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD0LB_1RE0RA_0RF1LF_1RA0RF_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
