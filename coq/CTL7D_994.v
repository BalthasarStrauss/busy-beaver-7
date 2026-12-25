(* CTL7D_994.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 994) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LG_0LE1LD_0RF0LE_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1RG_0RE1RD_0LF0RE_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1RG_---1LE_0RF0LB_0LE0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1LG_---1RE_0LF0RB_0RE0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1RG_---1LE_0RF0LE_0LB0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1LG_---1RE_0LF0RE_0RB0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1LE0RA_1LC1LF_0RG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1RE0LA_1RC1RF_0LG0RC_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1LE0RA_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1RE0LA_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_994_05 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RF_1LF1LE_0LD1LD_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0LF_1RF1RE_0RD1RD_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_994_06 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RF_1LF1LE_0RA1LD_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0LF_1RF1RE_0LA1RD_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_07 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LA0LD_0LE0LA_0RF0RG_0RC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RA0RD_0RE0RA_0LF0LG_0LC---_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_08 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0LC_1LA1LE_1RA0RF_1RD1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0RC_1RA1RE_1LA0LF_1LD1LE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_09 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0LF_1RC1LE_0RA0LD_---1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0RF_1LC1RE_0LA0RD_---1RA_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_10 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RB_1RA0LE_0RF0LD_1LC---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LB_1LA0RE_0LF0RD_1RC---_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_11 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RD_1RF0LE_1RC1LE_---0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LD_1LF0RE_1LC1RE_---0LG_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_12 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LE_0RB0LC_0LD1RF_---0RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1RE_0LB0RC_0RD1LF_---0LB_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_13 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LG_---0LE_1LF0RF_1LA1LE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1RG_---0RE_1RF0LF_1RA1RE_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_14 : ~halts (TM_from_str "1RB1LC_1RC1RG_1RD1LE_1LA1LG_1LD1RF_---0LC_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1LD1RE_1RA1RG_1RD1LF_---0RC_1LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_15 : ~halts (TM_from_str "1RB1LD_0LB0LC_1RD1RE_1LA0LF_0RC1RE_0LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0RC_1LD1LE_1RA0RF_0LC1LE_0RG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_16 : ~halts (TM_from_str "1RB1LD_0LB0LC_1RD1RE_1LA0LF_0RC1RE_0LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0RC_1LD1LE_1RA0RF_0LC1LE_0RG0LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_17 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RE_1RB0LA_0RF0LG_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LE_1LB0RA_0LF0RG_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_994_18 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RA_0RG1LE_0LF0LF_1RA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LA_0LG1RE_0RF0RF_1LA1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_19 : ~halts (TM_from_str "1RB1LD_0LC---_0RF1LD_1LE0LG_1RF0LA_0LE1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LF1RD_1RE0RG_1LF0RA_0RE1LG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_20 : ~halts (TM_from_str "1RB1LD_0LC---_0RF1LD_1LE0LG_1RF0LA_1RA1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LF1RD_1RE0RG_1LF0RA_1LA1LG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_21 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_22 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC1RE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC1LE_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_23 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_1LE1RF_1LF0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_1RE1LF_1RF0LG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_994_24 : ~halts (TM_from_str "1RB1LD_0LC---_1LD1RC_0RG0LE_1LF0LA_0LC0RC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD1LC_0LG0RE_1RF0RA_0RC0LC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
