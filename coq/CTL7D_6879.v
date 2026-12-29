(* CTL7D_6879.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6879) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_00 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD0RD_0RA1LE_1LF0LE_0LD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0RD0LD_0LA1RE_1RF0RE_0RD1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_1LE0LD_0RE1RA_0LG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LE_1RE0RD_0LE1LA_0RG---_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_1RD0RE_1LE---_0RG0LF_0LE0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1LD0LE_1RE---_0LG0RF_0RE0RC_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_03 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LC0LD_1RA1RE_0RA0LG_0RC0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RC0RD_1LA1LE_0LA0RG_0LC0RC_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_04 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LC1LD_1RG1RE_---0RA_0RC0LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RC1RD_1LG1LE_---0LA_0LC0RC_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_05 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_06 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_0LE0LF_0LF---_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_0RE0RF_0RF---_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6879_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF0RD_1LE1RF_0LB1LA_1RA1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_0LF0LD_1RE1LF_0RB1RA_1LA1LD_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD0RC_1RE1LF_1RC0LD_1RA1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RD0LC_1LE1RF_1LC0RD_1LA1RB_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6879_09 : ~halts (TM_from_str "1RB0RG_0LC1RE_0RD1LC_1LA1LB_0RA1RF_1LF0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0LD1RC_1RA1RB_0LA1LF_1RF0LB_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_10 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RF_0RE0LE_1RA0LF_1RC1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LF_0LE0RE_1LA0RF_1LC1RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_11 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1LA_1LE0LD_1RF---_0RF1RA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD1RA_1RE0RD_1LF---_0LF1LA_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6879_12 : ~halts (TM_from_str "1RB0RG_1LB1RC_0RA0RD_1LE0LC_0LF0LD_1RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_0LA0LD_1RE0RC_0RF0RD_1LA0RD_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6879_13 : ~halts (TM_from_str "1RB0RG_1LB1RC_1LD0RB_1RG0LE_1LF0RC_0LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1RD0LB_1LG0RE_1RF0LC_0RC1RE_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6879_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_1RA1RE_0RF0RC_0LB0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1RB_1LA1LE_0LF0LC_0RB0LE_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_15 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RE1LD_0LB1LD_1RA0RF_1RA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1LE1RD_0RB1RD_1LA0LF_1LA---_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6879_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_1LE1LB_1RF---_1RG0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_1RE1RB_1LF---_1LG0RG_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_0LE---_1LF1RB_0LB0RE_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_0RE---_1RF1LB_0RB0LE_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_18 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LF0RD_0RA0RE_1LB1RC_0LD0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RF0LD_0LA0LE_1RB1LC_0RD0RE_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_19 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF1LD_0LE0LD_1LB0LG_1RA---_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF1RD_0RE0RD_1RB0RG_1LA---_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6879_20 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA1LD_1LE0LD_1LA---_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA1RD_1RE0RD_1RA---_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD1LB_0LE0LD_1RE1RF_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD1RB_0RE0RD_1LE1LF_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6879_22 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RE_1LB1LD_1RF0RE_0RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LE_1RB1RD_1LF0LE_0LA0LB_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6879_23 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RA_1RE0RF_1LB0LB_1LB1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LA_1LE0LF_1RB0RB_1RB1RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6879_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LE0LC_1LF1LC_1RG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_0RE0RC_1RF1RC_1LG---_1LA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
