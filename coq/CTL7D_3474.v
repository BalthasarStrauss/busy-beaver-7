(* CTL7D_3474.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3474) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3474_01 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RD0LB_1LF1RE_0RF1RG_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_0LD0RB_1RF1LE_0LF1LG_1LA0RD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_02 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RF0RD_1RC0LE_1LD1RG_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1LF0LD_1LC0RE_1RD1LG_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_03 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RE0LD_0LC0LF_1RA0RC_1RG1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LE0RD_0RC0RF_1LA0LC_1LG1RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_04 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF0LD_1RE0LC_1RF1RF_1RA1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LF0RD_1LE0RC_1LF1LF_1LA1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_05 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LA1RD_1RG1LE_---0LF_1RD0LD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0RA1LD_1LG1RE_---0RF_1LD0RD_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_06 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1LB_0LE1LG_1RF0LC_0RA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD1RB_0RE1RG_1LF0RC_0LA1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_07 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF0LD_0LE0LC_1RE0RB_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF0RD_0RE0RC_1LE0LB_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_08 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LE0LD_0LB0LC_1RE1RA_1RE0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RE0RD_0RB0RC_1LE1LA_1LE0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_09 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RD0RA_0RF1LE_---0LC_1LB1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_1LD0LA_0LF1RE_---0RC_1RB1LD_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3474_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LA1LD_1RE0LF_1RE0RB_0LE0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RA1RD_1LE0RF_1LE0LB_0RE0RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD1RA_0LE0LB_1RF0LF_0LC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD1LA_0RE0RB_1LF0RF_0RC---_0LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_12 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0LD_0LE1LC_1RF0LE_1RE1RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1RD0RD_0RE1RC_1LF0RE_1LE1LG_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_13 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB0LF_1RG1RE_0LE0LF_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB0RF_1LG1LE_0RE0RF_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_14 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0LB_0LE1LD_1RF0LF_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0RB_0RE1RD_1LF0RF_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_15 : ~halts (TM_from_str "1RB0RC_0LC0LD_0RD1LB_0LE1RF_1LC1LA_0RG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RD_0LD1RB_0RE1LF_1RC1RA_0LG---_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_16 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LD1LA_0RF1LE_1LB0LG_1RF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RD_1RD1RA_0LF1RE_1RB0RG_1LF1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_17 : ~halts (TM_from_str "1RB0RC_0LC0LG_0LD1LC_1LE---_1RF1LB_0RG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0RD1RC_1RE---_1LF1RB_0LG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3474_18 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RA1RD_1LE---_1RF0LE_0RG0RC_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1LA1LD_1RE---_1LF0RE_0LG0LC_0RG1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_19 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LF_1RE1LA_1LC0LA_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RF_1LE1RA_1RC0RA_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_20 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD0RD_0LE0LD_1RF0LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LG_1RD0LD_0RE0RD_1LF0RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_21 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0RG_0RF1LC_1LD0RC_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0LG_0LF1RC_1RD0LC_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_22 : ~halts (TM_from_str "1RB0RC_1LA0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_23 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3474_24 : ~halts (TM_from_str "1RB0RC_1LA1LD_---0RB_1LB0RE_0LF1LE_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_---0LB_1RB0LE_0RF1RE_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
