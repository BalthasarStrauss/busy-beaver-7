(* CTL7D_4346.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4346) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC0LD_1RE0LG_0LE0RA_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC0RD_1LE0RG_0RE0LA_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4346_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC0LD_0RA1LE_0LA1LF_0LA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC0RD_0LA1RE_0RA1RF_0RA0LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4346_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC0LD_0RA1LE_0RE1LF_0LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC0RD_0LA1RE_0LE1RF_0RA0LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_1LE0RA_0RG1LF_0LE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_1RE0LA_0LG1RF_0RE0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LC1LD_0RB0LG_---1RA_0LA1LF_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RC1RD_0LB0RG_---1LA_0RA1RF_1LC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LC1LD_0RB1LG_---1RA_0LA1LF_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RC1RD_0LB1RG_---1LA_0RA1RF_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4346_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE0LA_---1RF_1LE0RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE0RA_---1LF_1RE0LG_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4346_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA0RC_0RA0LC_1LG---_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA0LC_0LA0RC_1RG---_1RD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4346_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LD0LB_1RE0LG_---0RF_1RC0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1RD0RB_1LE0RG_---0LF_1LC0LD_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0RD_0RA1LE_0LB1LF_1RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0LD_0LA1RE_0RB1RF_1LG---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0LG0RE_1LB1RF_1RG0LB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0RG0LE_1RB1LF_1LG0RB_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_11 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RA_1LB0LD_0LG0RD_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD0LA_1RB0RD_0RG0LD_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1LD_0LA0LC_1LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LA_1RE1RD_0RA0RC_1RG1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1LD_0LA0LC_1LG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LA_1RE1RD_0RA0RC_1RG1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1RB1LE_---0LF_1RD0LA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_1LB1RE_---0RF_1LD0RA_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RB_1LB0LE_0LA0RF_1LC---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LB_1RB0RE_0RA0LF_1RC---_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RA_0LE1LD_1RA1LA_---1LC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LA_0RE1RD_1LA1RA_---1RC_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RB_1LE1RC_1LA0LE_1LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LB_1RE1LC_1RA0RE_1RG0RC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4346_18 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD---_0RE1RD_1LF0RA_1LA0RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD---_0LE1LD_1RF0LA_1RA0LF_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_19 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD0LF_1RA1RE_1LA1RG_0LE0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD0RF_1LA1LE_1RA1LG_0RE0LB_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_20 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0LG_0RB0LE_1LA1LA_0LC---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0RG_0LB0RE_1RA1RA_0RC---_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_21 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_1LC1RF_1RB1LA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_1RC1LF_1LB1RA_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_1LA1LB_1RG0LF_1LE1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_---1RD_1RA1RB_1LG0RF_1RE1RF_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_23 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RD1LC_1RA1LE_---0LF_0RB0LD_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1LD1RC_1LA1RE_---0RF_0LB0RD_0LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4346_24 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RF0LE_---1RF_1LA1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_0LF0RE_---1LF_1RA1LD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
