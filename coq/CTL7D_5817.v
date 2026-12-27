(* CTL7D_5817.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5817) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_00 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA0RD_1LE1RD_1RG1LB_1LD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA0LD_1RE1LD_1LG1RB_1RD0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RE_1RF0RC_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1RC0LE_---1LF_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1LC0RE_---1RF_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LF_0RD---_1LB0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1RE1RF_0LD---_1RB0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LA0LD_1LE0RB_1LF---_0LC0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1RA0RD_1RE0LB_1RF---_0RC0RA_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LF1RD_1RG1LE_0LF0LE_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0RF1LD_1LG1RE_0RF0RE_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_07 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RF_1LE---_0LE1RB_1LF0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LF_1RE---_0RE1LB_1RF0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_08 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RA_0LE0LD_1LF1LA_0RG1LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LA_0RE0RD_1RF1RA_0LG1RD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_1RF0LE_0RE1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LA_1LF0RE_0LE1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5817_10 : ~halts (TM_from_str "1RB0RG_1RC1LC_0LD1RE_0RE0LC_0RF1RA_1RG---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0RD1LE_0LE0RC_0LF1LA_1LG---_1RD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD0LG_1LE0LF_1LC0LF_0LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD0RG_1RE0RF_1RC0RF_0RD0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RB_---0LF_0LB1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1LD0LB_1RE1LB_---0RF_0RB1RG_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_0LE0LC_0RF1LD_1RG0RB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_0RE0RC_0LF1RD_1LG0LB_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0LG_1RA0LF_0LC1RE_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0RG_1LA0RF_0RC1LE_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_0LE0LC_0RF1LD_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_0RE0RC_0LF1RD_1RE0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_16 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RD1LB_0RA1RD_0RA0LF_1LG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0LD1RB_0LA1LD_0LA0RF_1RG---_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5817_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_0RB1LG_0RF0RE_1RA0RD_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_0LB1RG_0LF0LE_1LA0LD_0RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_18 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_1LA0RG_0RC1LE_0RD1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LF_1RA0LG_0LC1RE_0LD1LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_19 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE1RG_1LA0RA_1LC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE1LG_1RA0LA_1RC0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_20 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_1LA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_1RA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_21 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RC_1RE1RD_1LF0RE_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LC_1LE1LD_1RF0LE_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_22 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LB1RC_1LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RB1LC_1RG0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5817_23 : ~halts (TM_from_str "1RB1LB_1LC0RB_0RC1LD_0LE0LA_1RA1LF_---0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_0LC1RD_0RE0RA_1LA1RF_---0RG_0RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5817_24 : ~halts (TM_from_str "1RB1LB_1LC1RC_---1LD_1LA1RE_1RF0LD_1LG0RE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---1RD_1RA1LE_1LF0RD_1RG0LE_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
