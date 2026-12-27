(* CTL7D_4132.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4132) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0RG_1LE1LE_1LF0LD_1RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD0LG_1RE1RE_1RF0RD_1LB0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4132_01 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0LC_1RE1LC_1RF1RA_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0RC_1LE1RC_1LF1LA_1LA0LG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_02 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RA0LC_1LG0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LA0RC_1RG0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_03 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LE_1LB0LC_1LC1RA_0RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RE_1RB0RC_1RC1LA_0LA1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_04 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD1RG_1RE1RA_1LF1LA_1RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD1LG_1LE1LA_1RF1RA_1LC0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE1LD_1LC1LF_0RB---_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE1RD_1RC1RF_0LB---_1LA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_06 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_0LE0LD_1RB1LF_0RG1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_0RE0RD_1LB1RF_0LG1RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4132_07 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB---_0RG1RA_1LF0RE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_0LG1LA_1RF0LE_0RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD1RG_1LE0LC_1LF0LD_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_0LD1LG_1RE0RC_1RF0RD_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1RE0LG_1LF1LB_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RD_1LE0RG_1RF1RB_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1RD_1LE0LE_1LG1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1LD_1RE0RE_1RG1RF_0RE0RA_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_0LD0RA_1LE---_0LF1LF_1RB0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_0RD0LA_1RE---_0RF1RF_1LB0RG_1RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_12 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LD_1LE0LC_1RA0LD_1LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RD_1RE0RC_1LA0RD_1RA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4132_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1LA_1LE0LC_1RA0LD_1RE0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1RA_1RE0RC_1LA0RD_1LE0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA---_1RE0RD_1LF0RC_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA---_1LE0LD_1RF0LC_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_15 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE1RA_1LC1LE_0LD0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RC_0RE1LA_1RC1RE_0RD0LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_16 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_0RE0RG_1RA0RC_1RE0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_0LE0LG_1LA0LC_1LE0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_18 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE0LD_1LB1LG_1RA1LE_0RE1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE0RD_1RB1RG_1LA1RE_0LE1LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_19 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD1LC_0RE1LA_---1RA_1RE1RG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD1RC_0LE1RA_---1LA_1LE1LG_0RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_20 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE0LD_0RE1LB_1RA1RG_1LC---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LE0RD_0LE1RB_1LA1LG_1RC---_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_21 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LA1LA_1LC1RE_0RD1LG_0LE0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RA1RA_1RC1LE_0LD1RG_0RE0RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_22 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LB---_1LF0LG_0RA1RB_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE1RD_1RB---_1RF0RG_0LA1LB_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0RB0LB_1RB1RA_1RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_0LB0RB_1LB1LA_1LG0RB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4132_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LA1RG_1RB1RA_1RD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_1RA1LG_1LB1LA_1LD0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
