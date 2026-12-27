(* CTL7D_2435.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2435) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1RE0LA_1LF0RE_0LA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1LE0RA_1RF0LE_0RA1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RE_0LF0LE_1RA0RC_1LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1LE_0RF0RE_1LA0LC_1RG0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RF_1LE0RF_0LA0LF_1RA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LF_1RE0LF_0RA0RF_1LA0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LE0RE_1LA1RF_0LA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LB_1RE0LE_1RA1LF_0RA1LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_04 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LF_---0RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RF_---0LG_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_05 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0LB_1RE0RF_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD0RB_1LE0LF_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_---1LD_1LE0RE_0RA1RD_1LG1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_---1RD_1RE0LE_0LA1LD_1RG1RF_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_07 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA1LG_---0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA1RG_---0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_08 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0RB_1LC0RE_1RD1LE_1LC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1RA0LB_1RC0LE_1LD1RE_1RC0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_09 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD1LA_1LD1LE_0LA1LF_1LC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0LD1RA_1RD1RE_0RA1RF_1RC0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_0LA1LE_1LE1LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE---_0RA1RE_1RE1RG_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE0RG_0LA0RA_1LA1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE0LG_0RA0LA_1RA1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE1RG_0LF---_1RA0LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE1LG_0RF---_1LA0RA_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_14 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RA_0LE1LG_1RG1LF_0LC---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LA_0RE1RG_1LG1RF_0RC---_1LC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_15 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RD_1RE---_0LA0RA_1LA1LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LD_1LE---_0RA0LA_1RA1RF_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_16 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RG_1RE1RA_1LA1LB_1LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LG_1LE1LA_1RA1RB_1RA0RE_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_17 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RD_0RE1RG_1RA1LF_0LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LD_0LE1LG_1LA1RF_0RD0RF_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1RE1LG_1RA0LG_---0RE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1LE1RG_1LA0RG_---0LE_0RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2435_19 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RB1LD_1LE0LB_0LF0LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LB1RD_1RE0RB_0RF0RG_0LA1LB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_20 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LB_1RE1LA_0RA0LB_1RD---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RB_1LE1RA_0LA0RB_1LD---_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1LA0LC_1LA0RE_0LA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1RA0RC_1RA0LE_0RA1RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2435_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB1LD_1LA0LE_1LC1RC_1LD0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB1RD_1RA0RE_1RC1LC_1RD0RG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2435_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC1LE_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RC1RE_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2435_24 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RE_1LE0RA_0LG1LD_0LD---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD1LE_1RE0LA_0RG1RD_0RD---_0RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
