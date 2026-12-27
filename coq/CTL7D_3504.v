(* CTL7D_3504.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3504) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_0LD1RF_1LD0LE_1RB1RC_1RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0RD1LF_1RD0RE_1LB1LC_1LA0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_01 : ~halts (TM_from_str "1RB0RB_1LA1LC_1RD0LA_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_1LD0RA_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_02 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LD1RC_0RE1LB_1RA0RF_---1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RD1LC_0LE1RB_1LA0LF_---1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_03 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RE1LD_0LC0RB_0RA0RF_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LE1RD_0RC0LB_0LA0LF_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA1RD_1RG1LE_---0LF_1RD0LD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA1LD_1LG1RE_---0RF_1LD0RD_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1LC_1RE0LD_1RA---_1LC0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD1RC_1LE0RD_1LA---_1RC0LG_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1LB_0LE1LF_1RF0LC_0RA---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD1RB_0RE1RF_1LF0RC_0LA---_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RG0LD_1LE1LF_0RB0LB_1LD0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LG0RD_1RE1RF_0LB0RB_1RD0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_08 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD0RA_1LE1LB_1RD0LF_0LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD0LA_1RE1RB_1LD0RF_0RD1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3504_09 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LC0LD_1RE0LF_0RA0RG_0LA1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RC0RD_1LE0RF_0LA0LG_0RA1LB_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_0RA0LF_1RA1LE_---0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RC_0LA0RF_1LA1RE_---0RG_1LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA0LC_1RF0LE_1LG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RC_1LA0RC_1LF0RE_1RG---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LC_1LA1LD_1RG0RF_1RE1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RC_1RA1RD_1LG0LF_1LE1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_1RA0LE_1LC0LG_0LF0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_1LA0RE_1RC0RG_0RF0LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LC0LG_0LB0RC_1RA---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RC0RG_0RB0LC_1LA---_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_15 : ~halts (TM_from_str "1RB0RB_1RC0LC_1RD0LG_1LE0LA_0LB1LF_0LE1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1LD0RG_1RE0RA_0RB1RF_0RE1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_16 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0LF_1LB1RA_---1LF_0LG1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0RF_1RB1LA_---1RF_0RG1RC_0LB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_17 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD1RC_0LG1LB_1RA1LF_---0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD1LC_0RG1RB_1LA1RF_---0RD_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_18 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LC_1LE1RG_1LF1LE_1RB0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD0RC_1RE1LG_1RF1RE_1LB0RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_19 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RD0LB_0RE0RF_1RF---_1RG1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_1LD0RB_0LE0LF_1LF---_1LG1LC_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_20 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RD0LD_1RE1LG_1LB0LA_1LA1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LD0RD_1LE1RG_1RB0RA_1RA1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_21 : ~halts (TM_from_str "1RB0RC_0RC1RF_0RD---_1LD0LE_1RA0LG_1RA0LE_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0LD---_1RD0RE_1LA0RG_1LA0RE_1LB1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3504_22 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RD_1LE0LB_0LF0LC_0LB1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LD_1RE0RB_0RF0RC_0RB1RG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_23 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LD1RC_0RA1LE_0LF0LD_0LB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1RD1LC_0LA1RE_0RF0RD_0RB1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3504_24 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RD1LC_1LB0RC_0LF0LG_---0RB_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1LD1RC_1RB0LC_0RF0RG_---0LB_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
