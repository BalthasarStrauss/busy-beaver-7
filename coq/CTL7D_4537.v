(* CTL7D_4537.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4537) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_0LA1RE_0RA0LB_1RF1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_0RA1LE_0LA0RB_1LF1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_01 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0RF---_1RA1LB_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0LF---_1LA1RB_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_02 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA1LD_---0LB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA1RD_---0RB_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_03 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LF_1LD0LE_0LF1LE_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RF_1RD0RE_0RF1RE_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD1RC_1RE0LB_1LE0LF_0LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0LD1LC_1LE0RB_1RE0RF_0RG1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_05 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG1LD_1RB---_0RE1RF_0LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RG1RD_1LB---_0LE1LF_0RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_06 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RF1LD_1LE0RA_1LF1RD_1LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_1LF1RD_1RE0LA_1RF1LD_1RG---_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4537_07 : ~halts (TM_from_str "1RB0RD_1LC---_1RA0LB_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LA0RB_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LG0LD_1LE1LC_1LA---_1RC0RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RG0RD_1RE1RC_1RA---_1LC0LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_09 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF---_0RG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF---_0LG0RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_10 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD0LA_0LB1RE_1RF0RA_0LG1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD0RA_0RB1LE_1LF0LA_0RG1RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4537_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF0RG_0LA---_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF0LG_0RA---_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RG1LD_1LA0LC_1LB0LF_0RA---_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LG1RD_1RA0RC_1RB0RF_0LA---_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RG_---1RA_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LG_---1LA_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_14 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE0LD_1LB---_0RA0RE_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE0RD_1RB---_0LA0LE_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF1LD_0LE0LC_1RE0LA_1RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF1RD_0RE0RC_1LE0RA_1LB0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4537_16 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LD0LC_0LE1LF_1LA---_1RA0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1RD0RC_0RE1RF_1RA---_1LA0RE_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4537_17 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1RD_1LE0RC_1RA0LB_0RA0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1LD_1RE0LC_1LA0RB_0LA0LC_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RG0LF_0RC1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LG0RF_0LC1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1RE0LF_1RB---_0RG0LG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1LE0RF_1LB---_0LG0RG_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_20 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0RA_0LE0LG_---1LF_1RA1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD0LA_0RE0RG_---1RF_1LA1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LD0LE_1LF---_0LA1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_0RD0LG_1RD0RE_1RF---_0RA1RE_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_22 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LC_1RE---_1RF1LF_0RG0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD1RC_1LE---_1LF1RF_0LG0RA_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_23 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1LA0RE_1RD1RF_0RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1RA0LE_1LD1LF_0LG1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4537_24 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LE0RD_1RF1LE_1RF0LG_---1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RE0LD_1LF1RE_1LF0RG_---1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
