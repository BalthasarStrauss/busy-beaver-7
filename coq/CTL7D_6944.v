(* CTL7D_6944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LB1LD_1LE0LA_1RF0RB_1RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RB1RD_1RE0RA_1LF0LB_1LA1LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_01 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1RD_1LF0LE_1RC0RE_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1LD_1RF0RE_1LC0LE_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_02 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0LG_1RE1RB_0LF0RG_0LA1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD0RG_1LE1LB_0RF0LG_0RA1RE_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RG_0RC1LE_1LF0LE_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LG_0LC1RE_1RF0RE_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_04 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB1RD_1RF---_0RB1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LE_1RB1LD_1LF---_0LB1LG_1LF0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_05 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RE_1LB1RD_1RF0LG_0RB1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LE_1RB1LD_1LF0RG_0LB1LE_---0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6944_06 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_1RA1LE_0LF0RB_0RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_1LA1RE_0RF0LB_0LA0RF_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6944_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_0RE0LD_0LC1RE_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LF_0LE0RD_0RC1LE_0LD1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF1LE_1LC---_0RD0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF1RE_1RC---_0LD0RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RC_0LG1LE_0LF1LD_1RA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LC_0RG1RE_0RF1RD_1LA1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_10 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1LB_1RE0LC_1RF---_0LG0RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA1RB_1LE0RC_1LF---_0RG0LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RD_1LE0LB_1LA1LE_0LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD1LD_1RE0RB_1RA1RE_0RG1LF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_12 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RG_0LE1LA_0LF0RF_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RD1LG_0RE1RA_0RF0LF_1LG---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LB_1LG0LE_1LB1RB_1RE0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RB_1RG0RE_1RB1LB_1LE0LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RF_0LE0LA_0LB1LE_1RG0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LF_0RE0RA_0RB1RE_1LG0LC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6944_15 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1RG1LF_1LE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1LG1RF_1RE1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_16 : ~halts (TM_from_str "1RB0LE_0RC0LE_0LD0RD_1LE0LG_1RA0RF_1RA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_0RD0LD_1RE0RG_1LA0LF_1LA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_17 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LE0LF_1RB0RB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RE0RF_1LB0LB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RF_1LE0LB_1LA1LD_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LF_1RE0RB_1RA1RD_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LF_1LD1LA_---0LF_1RG1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RF_1RD1RA_---0RF_1LG1RF_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_20 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0RF_0LA1LE_0LB1RC_0RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD0LF_0RA1RE_0RB1LC_0LG1LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_21 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RG1LD_1RD1RA_---0LF_1LG0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_0LG1RD_1LD1LA_---0RF_1RG0LB_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LG0LD_1RE1RB_0RF1LC_1LA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1RG0RD_1LE1LB_0LF1RC_1RA1LF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_23 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_0LC1RC_1LF0LG_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_0RC1LC_1RF0RG_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6944_24 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RB0LD_1LE1RC_1LC0LE_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LB0RD_1RE1LC_1RC0RE_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
