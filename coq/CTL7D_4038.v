(* CTL7D_4038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1RG_0RB0LF_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1LG_0LB0RF_0RB0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1LG0LE_---1LF_1LD0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD1RC_1RG0RE_---1RF_1RD0RG_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_02 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD0RG_1RA0LE_1LF0LB_0LD1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD0LG_1LA0RE_1RF0RB_0RD1LE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_03 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RG_---1LE_1RF1RC_1RA0LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LG_---1RE_1LF1LC_1LA0RG_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_04 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RB0LC_1RA0RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1LB0RC_1LA0LF_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RF0LC_1LA1RG_1RA1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1LF0RC_1RA1LG_1LA1LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_06 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4038_07 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RG_1RA1LE_1LF0LF_0LD1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RB0LG_1LA1RE_1RF0RF_0RD1RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LE_1LE0LA_1LC1LF_1RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1LD1RE_1RE0RA_1RC1RF_1LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_09 : ~halts (TM_from_str "1RB0RB_0LC1LB_1RF0LD_0RE0LG_1LA1RD_0LE---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RB_1LF0RD_0LE0RG_1RA1LD_0RE---_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_10 : ~halts (TM_from_str "1RB0RB_0LC1LF_0RD1LB_1RE1LF_---1RA_1LD1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_0LD1RB_1LE1RF_---1LA_1RD1LG_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_11 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LC_0RF0LE_0LG1LD_1LB1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_1LA1RC_0LF0RE_0RG1RD_1RB1RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_12 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LC0LD_1RA1LG_1RD1LF_0LE1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RC0RD_1LA1RG_1LD1RF_0RE1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_13 : ~halts (TM_from_str "1RB0RB_1LC---_0LA0LD_1RE0LE_0RF0LG_1LC1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RA0RD_1LE0RE_0LF0RG_1RC1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RD0RC_1LE1RA_0RD1LF_0LD0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LD0LC_1RE1LA_0LD1RF_0RD0RG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_15 : ~halts (TM_from_str "1RB0RB_1LC1LB_0LD0LB_1RE0RA_1RF---_1RD1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0RD0RB_1LE0LA_1LF---_1LD1LG_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_16 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD1RA_---0LE_1RF0LG_1LB0RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD1LA_---0RE_1LF0RG_1RB0LE_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0LE1RF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0RE1LF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_1LE1RA_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_1RE1LA_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_1RE1LF_1LA1RE_1LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_1LE1RF_1RA1LE_1RG0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_0RB1LE_---0LF_1RD0LD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_0LB1RE_---0RF_1LD0RD_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_21 : ~halts (TM_from_str "1RB0RB_1RC0LC_0LD1LD_1RE1LA_1RF0RG_1LC---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_0RD1RD_1LE1RA_1LF0LG_1RC---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_22 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4038_23 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4038_24 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RG_1RF0LE_1LD0LC_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LG_1LF0RE_1RD0RC_0LA0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
