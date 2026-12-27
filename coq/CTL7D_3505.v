(* CTL7D_3505.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3505) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_00 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LD1LC_1RE0LE_0RB1LG_0RA1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RF_0RD1RC_1LE0RE_0LB1RG_0LA1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_01 : ~halts (TM_from_str "1RB0RC_1LA1RA_1LD1RC_---0LE_1LA0LF_0LG1LF_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_1RD1LC_---0RE_1RA0RF_0RG1RF_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_02 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LE1LD_1LE1LC_0RF1LG_1RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_0RE1RD_1RE1RC_0LF1RG_1LB1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_03 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1RD_1RF0LE_0LA1LD_0LG1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1LD_1LF0RE_0RA1RD_0RG1LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_04 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LF1RD_0RC1LE_---0LF_1RG0LD_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1RF1LD_0LC1RE_---0RF_1LG0RD_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RG_---0LF_1LG1LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LG_---0RF_1RG1RG_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RF0RD_0LB1LE_1LD1LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LF0LD_0RB1RE_1RD1RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD0LD_1RE0LC_0LF0RG_1LA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD0RD_1LE0RC_0RF0LG_1RA1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_08 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_---0RE_0RF0LB_1RG1LC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_---0LE_0LF0RB_1LG1RC_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3505_09 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RD0LC_1RE1RA_0RF0RB_1LB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LD0RC_1LE1LA_0LF0LB_1RB1LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1RD0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1LD0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_11 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0LB_0RG1RE_1RB0RF_1LB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0LD0RB_0LG1LE_1LB0LF_1RB1LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_12 : ~halts (TM_from_str "1RB0RC_1LC1LD_1LG1LD_0LE0RA_0RE0LF_1LC---_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1RG1RD_0RE0LA_0LE0RF_1RC---_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1RA0LG_0RF---_0LA1RC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1LA0RG_0LF---_0RA1LC_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1RA0LG_0RF---_0LA1RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1LA0RG_0LF---_0RA1LD_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_15 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD0RA_0LE0RE_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD0LA_0RE0LE_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_16 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LC0LE_1RE1LD_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RC0RE_1LE1RD_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_17 : ~halts (TM_from_str "1RB0RC_1RC---_1LA0LD_1RE0LG_0RF0RG_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RA0RD_1LE0RG_0LF0LG_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_18 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_19 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_1RD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_1LD1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_20 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD1RE_0LB0LA_1RF1LE_1LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD1LE_0RB0RA_1LF1RE_1RD0LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_21 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RA_1LE0LD_1LF0LF_0RC---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1LA_1RE0RD_1RF0RF_0LC---_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_22 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA1LD_1LE0LG_1LB0LB_0RA1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1RA1RD_1RE0RG_1RB0RB_0LA1LA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_23 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_0RE1LD_1RF0LA_1RA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LG_0RD1RC_0LE1RD_1LF0RA_1LA1LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3505_24 : ~halts (TM_from_str "1RB0RD_0RC1LB_1LD1LG_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RB_1RD1RG_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
