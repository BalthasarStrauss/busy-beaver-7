(* CTL7D_3496.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3496) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_00 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD---_0RE0RG_1LF1RD_1LG0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD---_0LE0LG_1RF1LD_1RG0RB_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_01 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_02 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1LG_1LC1LA_1LF0RC_---1LD_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD1RG_1RC1RA_1RF0LC_---1RD_0RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_03 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_0RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_0LA1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_0RE1LD_1LC0LA_1LF1RE_---1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0LE1RD_1RC0RA_1RF1LE_---1RG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_0LE1LB_0LA0LF_1LE1LC_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_0RE1RB_0RA0RF_1RE1RC_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LC_1LE0RA_0RG1RF_1LA1RE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1RC_1RE0LA_0LG1LF_1RA1LE_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_07 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1RF_1RE0RG_1LF---_0LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD1LF_1LE0LG_1RF---_0RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RE1RA_0LD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LE1LA_0RD0LG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_09 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_0RB1RF_1LB0LB_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_0LB1LF_1RB0RB_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_0LE0LD_1RE1LC_1LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_0RE0RD_1LE1RC_1RA0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LA_0RE1LC_1LC1RF_1LF1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RA_0LE1RC_1RC1LF_1RF1LG_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0LC_1RG1RF_0RE0RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0RC_1LG1LF_0LE0LG_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_1LE1LA_1RG0LF_1RE0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_1RE1RA_1LG0RF_1LE0RD_0LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LB_1RE0LF_---1RF_1LA1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0RB_1LE0RF_---1LF_1RA1RF_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_15 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0LB_1RE1LD_1LB0RD_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0RB_1LE1RD_1RB0LD_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_16 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_17 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD0LC_0RE1LF_1RE0RA_0LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RD0RC_0LE1RF_1LE0LA_0RG0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LD_1LE0RF_1LF0LB_1LG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RD_1RE0LF_1RF0RB_1RG1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG0LD_1LE0LE_1RB0LA_1RB1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG0RD_1RE0RE_1LB0RA_1LB1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3496_20 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_1LE0RB_1RF0LA_0RA0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE0RD_1RE0LB_1LF0RA_0LA0LF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1LD_---1RF_0LB0RG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE1RD_---1LF_0RB0LG_1RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA1RD_---1LF_0RG0LG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA1LD_---1RF_0LG0RG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3496_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LE0LC_1RF1LG_0RA0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LE0RD_1RE0RC_1LF1RG_0LA0LF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3496_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RG_---1LE_1RA0LF_1LG1LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD0LG_---1RE_1LA0RF_1RG1RA_0RE0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
