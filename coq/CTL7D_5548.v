(* CTL7D_5548.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5548) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_00 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_1LE0RD_0LA1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RE_1RE0LD_0RA1RF_1LB0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_01 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LB_1LE1RD_0LA1LC_0LG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0RB_1RE1LD_0RA1RC_0RG1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0RD_0LA1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE0LD_0RA1RF_1LB0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RC_1LE1LF_0LD0LA_1LA1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LC_1RE1RF_0RD0RA_1RA1LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_0RA1RC_0RF0LF_0RC1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RB_0LA1LC_0LF0RF_0LC1RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_05 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1LB_1RE0LB_0RF1RD_0RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1RB_1LE0RB_0LF1LD_0LA0RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LB0LD_0RB---_0RA0RB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RB0RD_0LB---_0LA0LB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB1LD_0LE0LA_1RF0LC_1RB---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB1RD_0RE0RA_1LF0RC_1LB---_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_1RC0RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_1LC0LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD1LC_---0LE_1RA0LF_0RB1LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0LD1RC_---0RE_1LA0RF_0LB1RF_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LF0LD_1RA0LC_1RA---_0LG0RC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RF0RD_1LA0RC_1LA---_0RG0LC_0LD0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD1LC_---1RB_1RA0LF_0RB1LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD1RC_---1LB_1LA0RF_0LB1RF_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_13 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RF_1LE0LA_0LF1RF_0RB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LF_1RE0RA_0RF1LF_0LB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_14 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RG_0LE0LD_1LF0RG_0RA1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LG_0RE0RD_1RF0LG_0LA1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_15 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0LC_0RE1LC_---0RA_1RE0RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0RC_0LE1RC_---0LA_1LE0LF_1RF1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_0RA0LF_0RD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_0LA0RF_0LD1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_17 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA0LB_1LG0RE_1RF0LA_1RB1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA0RB_1RG0LE_1LF0RA_1LB1LE_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_0RB1LD_0RG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_0LB1RD_0LG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RG0LD_0LE0LC_1RF1LD_1LB0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LG0RD_0RE0RC_1LF1RD_1RB0LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_20 : ~halts (TM_from_str "1RB1LA_1LC1LG_---1LD_0RE1LB_0RF1RF_1LA1RE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_---1RD_0LE1RB_0LF1LF_1RA1LE_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_21 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RA_---0LE_0RE1LB_1RC1LG_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LA_---0RE_0LE1RB_1LC1RG_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5548_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LB_---0RD_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LG_0LB0RA_1LF0RB_---0LD_1RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5548_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LB_---0RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LG_0LB0RA_1LF0RB_---0LD_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5548_24 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LF_0RE0LA_1LE0LD_0RC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RF_0LE0RA_1RE0RD_0LC1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
