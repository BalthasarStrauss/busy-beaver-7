(* CTL7D_574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1LD_1RB0LG_1RF1RA_1RD---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1RD_1LB0RG_1LF1LA_1LD---_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1RD_1LG0RB_0RD1LF_0LD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1LD_1RG0LB_0LD1RF_0RD0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_0LE0LG_0RB1RB_---1LD_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LF0RD_0RE0RG_0LB1LB_---1RD_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_0RE1LG_0LB0RB_---1LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LF0RD_0LE1RG_0RB0LB_---1RD_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE0LD_1LA0RC_0RE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LF0RD_1RE0RD_1RA0LC_0LE0LG_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_05 : ~halts (TM_from_str "1RB0RC_1LC1RB_---0RD_0LE1LD_1RF0LF_1RG0LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_---0LD_0RE1RD_1LF0RF_1LG0RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_06 : ~halts (TM_from_str "1RB0RC_1LC1RB_0RE1LD_0LC1LF_1RA0RF_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_0LE1RD_0RC1RF_1LA0LF_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_07 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1RE_1LE1LF_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1LE_1RE1RF_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_08 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1RE_1LE1LF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1LE_1RE1RF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_09 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1RD0LB_0LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1LD0RB_0RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_10 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE1LD_1LB0LF_1RA0RD_0LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE1RD_1RB0RF_1LA0LD_0RG1RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_11 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LF0LD_1LE0RA_0LC1LG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RF0RD_1RE0LA_0RC1RG_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LF0LD_1LE0RA_0LC1LG_1RA1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RF0RD_1RE0LA_0RC1RG_1LA1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_13 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LA1LC_1RE1RE_1RG1LF_1RE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RA1RC_1LE1LE_1LG1RF_1LE0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_14 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE0RG_0LF0LE_1RF0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE0LG_0RF0RE_1LF0LC_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_15 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE0RG_0LF0LE_1RF0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE0LG_0RF0RE_1LF0LC_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_16 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE0RG_0LF0LE_1RF0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE0LG_0RF0RE_1LF0LC_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_17 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE0RG_0LF0LE_1RF0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE0LG_0RF0RE_1LF0LC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_18 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE1RG_0LF0LE_1RF0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE1LG_0RF0RE_1LF0LC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_19 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE1RG_0LF0LE_1RF0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE1LG_0RF0RE_1LF0LC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_20 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1LD1RE_---0LF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1RD1LE_---0RF_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_21 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1LE0RE_---1RF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1RE0LE_---1LF_0RG0RF_1LG0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_574_22 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1LE1RE_---1RF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1RE1LE_---1LF_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_574_23 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1RE0LA_---1LF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1LE0RA_---1RF_0RG0RF_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_574_24 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1RE0LG_---1LF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1LE0RG_---1RF_0RG0RF_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
