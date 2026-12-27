(* CTL7D_5256.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5256) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_00 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LE1LE_1LA1LE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RE1RE_1RA1RE_0RC1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LC1RD_1RE1RG_1LA1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RC1LD_1LE1LG_1RA1LE_1RE0RA_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RG_1RE1LC_1RF0RF_1LA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0LG_1LE1RC_1LF0LF_1RA0RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_03 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RG_1RA0LE_1RD1LD_1RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LG_1LA0RE_1LD1RD_1LB0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LD_1LE1RA_0LA1LF_0LB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RD_1RE1LA_0RA1RF_0RB0LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_05 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0RA_0RE0LA_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1RD0LA_0LE0RA_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5256_06 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RF1LA_---1RE_0LF0RE_1RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LF1RA_---1LE_0RF0LE_1LA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_07 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LF_1RE0LE_1LC0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RF_1LE0RE_1RC0LA_1RA0RF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD1LG_0RE1RB_1LF---_0LC0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD1RG_0LE1LB_1RF---_0RC0RA_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_09 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD0RB_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD0LB_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_10 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RA0LD_1LA0LD_---1RF_0RC0RB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1LA0RD_1RA0RD_---1LF_0LC0LB_1LD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LF0LD_1RE1LC_0RB0RB_---1RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RF0RD_1LE1RC_0LB0LB_---1LA_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE1LC_0LF0LE_0RA1RB_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1RE1RC_0RF0RE_0LA1LB_1LG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_13 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LE1LD_1LE0LA_0LF0LG_0RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RE1RD_1RE0RA_0RF0RG_0LG---_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_14 : ~halts (TM_from_str "1RB1RA_0LC0RB_0LE1LD_1LC0LC_1LF0RG_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LB_0RE1RD_1RC0RC_1RF0LG_1RA0LE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_15 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA0LG_1RD0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA0RG_1LD0RC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA1LD_1LC0LC_1RG0RF_---0RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA1RD_1RC0RC_1LG0LF_---0LA_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_17 : ~halts (TM_from_str "1RB1RA_1RC---_0LD1RG_1LF1LE_1RC0LC_0RA1LD_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_0RD1LG_1RF1RE_1LC0RC_0LA1RD_0LF0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_18 : ~halts (TM_from_str "1RB1RB_0LC0RC_1RE1LD_1LB0LA_0RA1RF_0RG0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LC_1LE1RD_1RB0RA_0LA1LF_0LG0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_19 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1RF_0LE1LF_1LF0RC_1RA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD1LF_0RE1RF_1RF0LC_1LA0RD_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5256_20 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_0LC1LD_1RF---_1RA1LB_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0RE0RD_0RC1RD_1LF---_1LA1RB_1LF1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_21 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1RA_1LE0RE_1LF0LG_1RA1LE_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_0LD1LA_1RE0LE_1RF0RG_1LA1RE_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_22 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD1RG_1LE0RC_---0LF_0LG0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_1LD1LG_1RE0LC_---0RF_0RG0RC_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5256_23 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RE_1RA0LE_1RF1LF_0LD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LE_1LA0RE_1LF1RF_0RD0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5256_24 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD0RA_1LA0LE_0LB---_0LG0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD0LA_1RA0RE_0RB---_0RG0LB_0RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
