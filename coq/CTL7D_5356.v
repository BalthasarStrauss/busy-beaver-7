(* CTL7D_5356.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5356) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_00 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA1RF_1LB1LE_0LD0RF_1RA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA1LF_1RB1RE_0RD0LF_1LA0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1RF_0RC1LE_0LC0LG_0RE1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1LF_0LC1RE_0RC0RG_0LE1RD_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5356_02 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LA0RE_0LC0LD_1RF1LB_1RG---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RA0LE_0RC0RD_1LF1RB_1LG---_1RD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0RC_---1LE_0LF0LB_0RC0LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RA0LC_---1RE_0RF0RB_0LC0RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD---_1LE0LF_1RF0LD_1LD0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD---_1RE0RF_1LF0RD_1RD0LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5356_05 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RG1RD_0LA1LF_1LD1LF_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_0LG1LD_0RA1RF_1RD1RF_1LG0RE_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_06 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RD0LB_0RA1RD_1LB0LG_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LD0RB_0LA1LD_1RB0RG_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0RE0RF_1RA0LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_0LE0LF_1LA0RF_1RE1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5356_08 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD0LD_1LA0LE_0LG1RF_0RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD0RD_1RA0RE_0RG1LF_0LB1LE_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RE1LD_1LC0LF_---1RA_1LC1LG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LE1RD_1RC0RF_---1LA_1RC1RG_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_0RF1LE_0RG1LF_0LG0LB_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_0LF1RE_0LG1RF_0RG0RB_1RA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_11 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RB_1LE0LC_0RF0LD_---1RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LB_1RE0RC_0LF0RD_---1LA_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0RD_1RC1RG_1LF0LC_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0LD_1LC1LG_1RF0RC_1LA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5356_13 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RE1LD_1LC0LD_1LA0RB_1RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LE1RD_1RC0RD_1RA0LB_1LG1LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RE1LD_1LC0LC_0RG1RA_1RB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LE1RD_1RC0RC_0LG1LA_1LB1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_15 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD---_1LE1LD_0LF0LD_1RG0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD---_1RE1RD_0RF0RD_1LG0RF_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_16 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_17 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_18 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_19 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1LE_1RA0RD_0LB1RB_---1RG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1RE_1LA0LD_0RB1LB_---1LG_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_20 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5356_21 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE1LD_1RA0LG_1RE1LE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE1RD_1LA0RG_1LE1RE_0RE0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RG0RB_1RE1RD_1LF---_1LB0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LG0LB_1LE1LD_1RF---_1RB0RB_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5356_23 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1LD_1RE0LG_1LA0RC_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RE1RD_1LE0RG_1RA0LC_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5356_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE1LB_1LA---_1RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE1RB_1RA---_1LG0RC_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
