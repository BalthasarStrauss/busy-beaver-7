(* CTL7D_5730.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5730) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_1LE---_1LF1RE_0LA0LC_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LE_1RE---_1RF1LE_0RA0RC_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LE1LD_0RD1LF_0LF1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RE1RD_0LD1RF_0RF1LA_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_02 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1LF_1LE1RD_0LA1LC_1RF0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1RF_1RE1LD_0RA1RC_1LF0RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_03 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD1RC_1RE1RD_1LB1LA_1RA0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD1LC_1LE1LD_1RB1RA_1LA0RB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_04 : ~halts (TM_from_str "1RB1LG_0RC1RG_0RD0RF_1LE---_0LE1RA_1RD0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_0LD0LF_1RE---_0RE1LA_1LD0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_05 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0RD_1LE1RC_0LB0LF_---1LB_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0LD_1RE1LC_0RB0RF_---1RB_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1LA0RB_0RF0LF_1RF0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1RD_1RA0LB_0LF0RF_1LF0LB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_1LA1LC_1RE0RF_1LD1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_1RA1RC_1LE0LF_1RD1LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LF0LD_0RD1LE_1RB0LA_1RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RF0RD_0LD1RE_1LB0RA_1LE0LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LE1RD_1LB0RD_0RA0LE_---1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RE1LD_1RB0LD_0LA0RE_---1LG_0RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LE1LE_1LF0LC_1LA0RF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1RE1RE_1RF0RC_1RA0LF_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_11 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_0RB1LE_1LF0LD_1RG0LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LF_0LB1RE_1RF0RD_1LG0RA_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RB_1RE0RB_1LF---_0RC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0LB_1LE0LB_1RF---_0LC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_13 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_0RD0LC_1RF---_0RB0RF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_0LD0RC_1LF---_0LB0LF_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_14 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB1RE_1LC1LB_---0RF_0LA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB1LE_1RC1RB_---0LF_0RA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_15 : ~halts (TM_from_str "1RB1LG_1RC1RG_0RD0RC_1LE0RF_0LE0RB_1LA---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_0LD0LC_1RE0LF_0RE0LB_1RA---_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_16 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0RD_1RE0LF_1LB0RA_0LG0RD_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_---0LD_1LE0RF_1RB0LA_0RG0LD_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_17 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LB_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RB_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_18 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD---_1RE0RE_0RA1LF_1LC1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1RD---_1LE0LE_0LA1RF_1RC1RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_19 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD0RC_0LD1LE_1LF1RC_0RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RD0LC_0RD1RE_1RF1LC_0LA0LG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RA1LD_0LE1LE_0LA1RF_1LG0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LA1RD_0RE1RE_0RA1LF_1RG0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5730_21 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA0LG_1LE0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA0RG_1RE0LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5730_22 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0LE0LC_0RF1LD_1RF1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0RE0RC_0LF1RD_1LF1RB_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0RE0LE_0RG0LF_1LG1LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0LE0RE_0LG0RF_1RG1RC_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5730_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LA1LE_0LG0LF_0RB0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RA1RE_0RG0RF_0LB0RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
