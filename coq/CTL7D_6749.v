(* CTL7D_6749.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6749) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_00 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1RB0LA_0RB0LD_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1LB0RA_0LB0RD_1LD0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6749_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RG_1LE---_1LF1LE_0LG0RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LG_1RE---_1RF1RE_0RG0LB_1LA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6749_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RB_1RA0LC_0LF0LD_0LG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LB_1LA0RC_0RF0RD_0RG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1LD_---1LF_1RA1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LE_1RA1RD_---1RF_1LA1LG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_04 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RF_1RA1LE_1LG1LA_1RC1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LF_1LA1RE_1RG1RA_1LC1LB_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6749_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_1RA1LD_---0LF_1LB0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LA_1LA1RD_---0RF_1RB0RG_1LD0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6749_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LA_0RD0RF_---0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RA_0LD0LF_---0RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6749_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LA_0RD1RF_---0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RA_0LD1LF_---0RG_0LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_08 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0RC_1LA0RF_0LF1RD_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0LC_1RA0LF_0RF1LD_1RG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB---_0RE1RD_0RF0RA_0RG0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB---_0LE1LD_0LF0LA_0LG0RG_1RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RG0LA_1LB0LC_---0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LG0RA_1RB0RC_---0LA_1RC0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RG0LA_1LB0LC_---0RA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LG0RA_1RB0RC_---0LA_1RE0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LG_---0LA_1LA0LC_1LA1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RG_---0RA_1RA0RC_1RA1LE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LD0RC_1LA1RE_1LF1LG_---0LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0RD0LC_1RA1LE_1RF1RG_---0RD_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LD1LA_1RE1RA_1RB1RE_1LG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RD1RA_1LE1LA_1LB1LE_1RG0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_15 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LD_1LE0RA_0LF0LE_0RG1RA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RD_1RE0LA_0RF0RE_0LG1LA_1LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_16 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_0LC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_0RC0RE_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_17 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD1LD_1LD1RE_0RE0LA_0LG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_0LD1RD_1RD1LE_0LE0RA_0RG0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_18 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1LA_---0RE_0RF1RE_1RG1RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1RA_---0LE_0LF1LE_1LG1LC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6749_19 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RG1RD_1RE1RA_1LA0LD_0RC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_1LG1LD_1LE1LA_1RA0RD_0LC0RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_20 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RE0LD_0LB1RC_1LA1RF_1LG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LE0RD_0RB1LC_1RA1LF_1RG0LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_21 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LF0LD_0LE0RE_0RB0RA_1RE1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RF0RD_0RE0LE_0LB0LA_1LE1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_22 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RD0LB_0LA0RE_1RD0RA_0LC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0LD0RB_0RA0LE_1LD0LA_0RC0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6749_23 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1LC_1RE1LG_1LB0RF_0LA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD1RC_1LE1RG_1RB0LF_0RA0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6749_24 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LG0LD_0LE1LD_0LF1RG_0RB1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RG0RD_0RE1RD_0RF1LG_0LB1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
