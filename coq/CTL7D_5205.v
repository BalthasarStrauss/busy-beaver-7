(* CTL7D_5205.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5205) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1RD0LG_1LD0RE_1RB0LF_0LA---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1LD0RG_1RD0LE_1LB0RF_0RA---_1LD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_01 : ~halts (TM_from_str "1RB1LD_0LC0LF_0LD1LC_0RD0LE_1RA1LB_1LG0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RF_0RD1RC_0LD0RE_1LA1RB_1RG0LE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5205_02 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF1LG_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF1RG_1LA0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5205_03 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LA0LD_1LE---_0LC1RF_1RB0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1RA0RD_1RE---_0RC1LF_1LB0LG_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5205_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD1RA_1LE0LA_0LF0LE_0RB1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD1LA_1RE0RA_0RF0RE_0LB1LC_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_0LF0RE_1LA1LD_1LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC1LA_0RF0LE_1RA1RD_1RG1RC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RF_1LE0LC_1LA1LC_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LF_1RE0RC_1RA1RC_1LG0RC_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_07 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1LC_1RE1LE_1RF0LG_1RA0RD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RD1RC_1LE1RE_1LF0RG_1LA0LD_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_08 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LE0RA_0RE---_0RF0LB_1RC1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RE0LA_0LE---_0LF0RB_1LC1LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_---0RD_1RG0LE_1LF1LG_1RG1LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---0LD_1LG0RE_1RF1RG_1LG1RF_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_10 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LF0RA_0RB1RE_0RF---_0RG0LB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1RF0LA_0LB1LE_0LF---_0LG0RB_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RD1RC_0LE0LG_0LF1LF_0LA1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LD1LC_0RE0RG_0RF1RF_0RA1RE_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RE_0LA1LA_0RF0RG_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0LE_0RA1RA_0LF0LG_---1LG_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0RA_0LA1LF_0RC0LD_1RF0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0LA_0RA1RF_0LC0RD_1LF0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RA_---1RE_0LG0LF_0LG1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LA_---1LE_0RG0RF_0RG1RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_15 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RE1LE_0LB0LA_0LG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LE1RE_0RB0RA_0RG1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_16 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1LC_1RG1RA_1RD0LF_1LC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1LD1RC_1LG1LA_1LD0RF_1RC1RD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_17 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LB_1RE1LA_1LF0RD_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RB_1LE1RA_1RF0LD_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_18 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RG_1RE0LA_1LF0RG_---1LD_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LG_1LE0RA_1RF0LG_---1RD_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_1LE1RA_1RG0LF_0LE0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RE_1RE1LA_1LG0RF_0RE0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RG1LD_1RB0LE_1RF1LB_0RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LG1RD_1LB0RE_1LF1RB_0LF0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5205_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RC1LA_0RG0RB_0LF---_0LA1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LC1RA_0LG0LB_0RF---_0RA1LG_0RB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RB0LD_1RE0RG_1RB0LG_0LA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LB0RD_1LE0LG_1LB0RG_0RA0LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_23 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1LA_1RF0RB_1LA0LB_---0RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1RA_1LF0LB_1RA0RB_---0LG_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5205_24 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1LC1RF_0LG1RF_0RE0RB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_1RC1LF_0RG1LF_0LE0LB_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
