(* CTL7D_6372.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6372) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RD0LD_0RE0LC_1RF1LA_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0LD0RD_0LE0RC_1LF1RA_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RF_1RE1RD_1LA0RA_0LG0LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LF_1LE1LD_1RA0LA_0RG0RA_0LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB---_1LA1RC_1RD0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB---_1RA1LC_1LD0RG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_03 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA---_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE1LD_0LC0RF_1RF---_1RA0LD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE1RD_0RC0LF_1LF---_1LA0RD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6372_05 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LE0RD_0RB1RD_0LA0LF_0RD0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RE0LD_0LB1LD_0RA0RF_0LD0RE_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LB1RD_0LD1RE_0RF0RE_1LD1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1RB1LD_0RD1LE_0LF0LE_1RD1RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RC_0LE1LB_1LA0RC_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LC_0RE1RB_1RA0LC_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD---_0LD1RA_1LE1RF_1LG0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD---_0RD1LA_1RE1LF_1RG0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0LE_1LE1RG_1LC1LA_---1LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0RE_1RE1LG_1RC1RA_---1RE_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_10 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE0RB_1LA0LA_1LC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE0LB_1RA0RA_1RC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_11 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1LC_1LB1RD_1LF0LB_0LG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RE_0LD1RC_1RB1LD_1RF0RB_0RG---_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE0LA_1LF1RG_0LG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE0RA_1RF1LG_0RG---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE1LG_0RF0LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RF0RD_1RE1RG_0LF0RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_14 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RF_1LF---_0RG0LE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LF_1RF---_0LG0RE_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF1RD_0LB1LE_1LA0LC_1LG---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RF1LD_0RB1RE_1RA0RC_1RG---_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1LC_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1RC_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6372_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0LE---_0LC0RC_1RA0RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_0RE---_0RC0LC_1LA0LA_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_19 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0RB_0LE0RC_1LD1LF_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0LB_0RE0LC_1RD1RF_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_20 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD1RC_1LE1LG_---0LF_1RA1RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD1LC_1RE1RG_---0RF_1LA1LB_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_21 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0RC_1LG1LE_---0LF_1RA1RB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0LC_1RG1RE_---0RF_1LA1LB_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_22 : ~halts (TM_from_str "1RB0RD_1LC0LF_---1RA_1RE0LG_1LF0RA_1RA1LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_---1LA_1LE0RG_1RF0LA_1LA1RG_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_23 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE1RE_0RB1LF_1LF0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE1LE_0LB1RF_1RF0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6372_24 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RD_1RB0RE_0RF1RF_0RB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LD_1LB0LE_0LF1LF_0LB1RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
