(* CTL7D_3187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3187_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LA_1RF0LA_1RD1LE_0RB---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1RA_1LF0RA_1LD1RE_0LB---_1LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA1LD_0LD1RF_0RE1RD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA1RD_0RD1LF_0LE1LD_0LC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_1LE0RE_1LB0LB_0LB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LF_1RE0LE_1RB0RB_0RB1LG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_---1LB_1LF1LE_0RD0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_---1RB_1RF1RE_0LD0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LF_1LE---_1RA1LA_0RG0RE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RF_1RE---_1LA1RA_0LG0LE_0RE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LD_1LF0RA_1LC---_1LA0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0RD_1RF0LA_1RC---_1RA0LA_0RC0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_1LC0RF_1LA0RB_1LE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LE0LD_1RC0LF_1RA0LB_1RE1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LE_1RC1LE_1RG0RF_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RE_1LC1RE_1LG0LF_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LG_1RE0LE_1LE0LA_0LG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RG_1LE0RE_1RE0RA_0RG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_09 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_0LA1LE_1LE1LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE---_0RA1RE_1RE1RG_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE1RG_0LA0RA_1LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE1LG_0RA0LA_1RA1RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1RE1LA_1LE1LF_0LD1LD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1LE1RA_1RE1RF_0RD1RD_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3187_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0RG_1LD1RE_---1LB_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0LG_1RD1LE_---1RB_1LG0RG_1LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3187_13 : ~halts (TM_from_str "1RB0LF_0RC1LE_0LD---_1RE0RA_1LF0RD_1LD1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0RD---_1LE0LA_1RF0LD_1RD1RG_0LB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3187_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RE_0LE1LG_1LG1LA_---0RB_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0LE_0RE1RG_1RG1RA_---0LB_0LE1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_15 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RA_1LE1LG_1LB1LF_0LE1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LA_1RE1RG_1RB1RF_0RE1RD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_0RE1LB_1LF1RB_1LA0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_0LE1RB_1RF1LB_1RA0RA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_17 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LG_0RE1RB_---1RF_1LA1LF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1RG_0LE1LB_---1LF_1RA1RF_0LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_18 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RB1RD_1LD1LE_1RA0LE_---1LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LB1LD_1RD1RE_1LA0RE_---1RG_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_19 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LD0LB_1RE1RB_1RA0RE_---0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0RD0RB_1LE1LB_1LA0LE_---0LD_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3187_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1RB_0RB0RA_1LF---_1LG0LC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1LB_0LB0LA_1RF---_1RG0RC_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE1RG_---1LF_1LC1RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE1LG_---1RF_1RC1LF_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_22 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_0LE---_1LF1LE_1LA1RG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_0RE---_1RF1RE_1RA1LG_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_23 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RF0LD_1LE0LC_1LB---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LF0RD_1RE0RC_1RB---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3187_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0LC0RE_1LB1RE_1LG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0RC0LE_1RB1LE_1RG0RC_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
