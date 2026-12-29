(* CTL7D_6741.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6741_00 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RC1RD_0LB1RE_---1RF_1LG0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LC1LD_0RB1LE_---1LF_1RG0LA_0RA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6741_01 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_0RA1RG_1LF1RE_1RD1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_0LA1LG_1RF1LE_1LD1LA_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6741_02 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6741_03 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RE1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LE1RB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_04 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_05 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6741_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1LC_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1RC_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD0LC_1LA0RA_1LE0RB_1LG---_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD0RC_1RA0LA_1RE0LB_1RG---_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD1RA_1LE1LD_1LB1RE_1RG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD1LA_1RE1RD_1RB1LE_1LG0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE1RG_1LA0LD_0RE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE1LG_1RA0RD_0LE0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_10 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD1LG_1RE0RA_0RA1RD_1RE0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD1RG_1LE0LA_0LA1LD_1LE0LD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LC0LE_1LB1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RC0RE_1RB1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LG1LE_0LC1RE_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RG1RE_0RC1LE_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_13 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_1RB0LE_1LB1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_1LB0RE_1RB1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_14 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE1RB_0RA0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE1LB_0LA0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0LE0LB_1RA0LD_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_0RE0RB_1LA0RD_1LC0LG_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_16 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD1LC_1RE1LB_0RA---_1RG1RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD1RC_1LE1RB_0LA---_1LG1LA_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_17 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_0RA1LB_0RA1RE_---1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_0LA1RB_0LA1LE_---1LG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1RD_1LF0LE_1LA1LD_1RG0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1LD_1RF0RE_1RA1RD_1LG0RG_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_1RE0LG_1RB0RA_1RD0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_1LE0RG_1LB0LA_1LD0RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_1RE0LG_1RB0RA_1RD0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_1LE0RG_1LB0LA_1LD0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_21 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LC1LD_1RE1RA_1RC0LB_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RC1RD_1LE1LA_1LC0RB_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_22 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA1LD_1RB---_1LE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA1RD_1LB---_1RE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RF1LD_1RB---_1LE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LF1RD_1LB---_1RE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6741_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LD_1LE0LG_0RF0RG_---1RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RD_1RE0RG_0LF0LG_---1LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
