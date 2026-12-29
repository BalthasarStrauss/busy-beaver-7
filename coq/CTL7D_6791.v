(* CTL7D_6791.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6791) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LA_1LC0RE_---0RF_0RC0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1RA_1RC0LE_---0LF_0LC0RC_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_---0RE_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_---0LE_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LE0RE_0LG0RF_0RC0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RE0LE_0RG0LF_0LC0RD_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_03 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RF0LE_0LG1RD_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LF0RE_0RG1LD_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_04 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_1LE0RE_0RG0RF_0RC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_1RE0LE_0LG0LF_0LC0RD_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6791_05 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RD1LD_0RA0LB_1LD0RE_1LG1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_0LD1RD_0LA0RB_1RD0LE_1RG1RF_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_06 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RA1LD_0LE0RF_1RD1LF_0RG1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_0LA1RD_0RE0LF_1LD1RF_0LG1RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_07 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE0LD_1RA1RC_1RD0LE_0RG---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RE0RD_1LA1LC_1LD0RE_0LG---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6791_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1RC_1RA0LB_0LE0RF_0RA---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1LC_1LA0RB_0RE0LF_0LA---_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_09 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LB1RD_1RC0RA_1RG0LF_1LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_1RB1LD_1LC0LA_1LG0RF_1RD1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_10 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RC_1RA1LF_1LB0LG_1LE1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RA_1RD1LC_1LA1RF_1RB0RG_1RE1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6791_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_1LD1LE_0RC0LF_1RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD0RF_1RD1RE_0LC0RF_1LA0RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_12 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0LG_0RE---_1LC0LF_1LA1LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0RG_0LE---_1RC0RF_1RA1RE_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_13 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD0RB_0RE1LF_1LB1RA_1LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD0LB_0LE1RF_1RB1LA_1RG0RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6791_14 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LB0RD_1RC0RD_1LA1LF_0LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RB0LD_1LC0LD_1RA1RF_0RG1RE_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6791_15 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD0LB_1RE1RG_1RF0RA_0LE0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD0RB_1LE1LG_1LF0LA_0RE0LD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_16 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_---1RE_0RA1RF_0RB1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_---1LE_0LA1LF_0LB1LG_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF1LD_0RB0LF_1RB0RB_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF1RD_0LB0RF_1LB0LB_1LG0RE_---1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6791_18 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1LD_1RA0LC_1RF1LD_---0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD1RD_1LA0RC_1LF1RD_---0LG_1RB0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6791_19 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1RE0LC_0RD---_0RB1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1LE0RC_0LD---_0LB1LG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LD_1RA1LD_---1RF_1RG0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RD_1LA1RD_---1LF_1LG0RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RF0LD_1RA0LA_0RB1RG_0LA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LF0RD_1LA0RA_0LB1LG_0RA0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_22 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LF0LD_0LE0LB_0RF0LB_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RF0RD_0RE0RB_0LF0RB_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_23 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0LD_1LE0LC_0RA0LA_1LE1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RF0RD_1RE0RC_0LA0RA_1RE1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6791_24 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RF0LD_1LE1LC_0RA1RC_1LE1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LF0RD_1RE1RC_0LA1LC_1RE1LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
