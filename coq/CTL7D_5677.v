(* CTL7D_5677.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5677) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_00 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD0RG_1LA0RE_1RF0RC_1LD---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD0LG_1RA0LE_1LF0LC_1RD---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RC_0LA0LE_1LF0RB_0LD1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LC_0RA0RE_1RF0LB_0RD1LC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_02 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD1LA_1RE1RG_1LF1RE_---1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD1RA_1LE1LG_1RF1LE_---1RG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_04 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LA_1LA1RE_1LF1RC_0LA0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RA_1RA1LE_1RF1LC_0RA0LG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_05 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RE1LD_0LC1RA_1LF0RE_1RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LE1RD_0RC1LA_1RF0LE_1LB1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0LC_0RE1LF_0RB1RB_0LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD0RC_0LE1RF_0LB1LB_0RA0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD1RG_1LD1RE_0RA0LB_0RE1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD1LG_1RD1LE_0LA0RB_0LE1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5677_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RB_0RA1LE_1RC1LD_---0RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1LB_0LA1RE_1LC1RD_---0LG_1RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_09 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB1RA_0LE0RC_0RB1LF_1LB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB1LA_0RE0LC_0LB1RF_1RB1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_0RE0RB_1LF0RG_1LC0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA1RE_0LE0LB_1RF0LG_1RC0RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LC0RF_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LC_1LE0RG_1LA0LD_0LA0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0RC_1RE0LG_1RA0RD_0RA0LB_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_13 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LF_1RE0LG_1RC---_0LD0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RF_1LE0RG_1LC---_0RD0LF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0RE_1LF1RE_1RC0LD_---1LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0LE_1RF1LE_1LC0RD_---1RG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5677_15 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RD_0RG1RF_0RD---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_0LE0LD_0LG1LF_0LD---_0RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5677_16 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RA0RD_1RE---_0RG1LF_0LE0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LA0LD_1LE---_0LG1RF_0RE0RF_0LB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RA1LE_1LE1RB_0LG1LF_---1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LA1RE_1RE1LB_0RG1RF_---1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_18 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_1RE0LA_0LF0RE_1RA---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LC1RD_1LE0RA_0RF0LE_1LA---_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_19 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LG0LD_1LE---_1RB0LF_0LC1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RG0RD_1RE---_1LB0RF_0RC1RF_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_20 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LG0RD_1RF1LE_1LD---_1LA1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RG0LD_1LF1RE_1RD---_1RA1LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_21 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_0RF1LF_---1LG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_0LF1RF_---1RG_1RA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_22 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_---0LG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA0RF_---0RG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RG1LD_1LA1LE_1RB0LF_1RE0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LG1RD_1RA1RE_1LB0RF_1LE0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5677_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RF1LD_1LE1LA_1LF0RB_1LG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LF1RD_1RE1RA_1RF0LB_1RG0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
