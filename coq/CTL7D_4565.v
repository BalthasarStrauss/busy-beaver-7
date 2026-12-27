(* CTL7D_4565.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4565) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LG_---0LE_1LA1RF_1RE0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RG_---0RE_1RA1LF_1LE0LA_1LB1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LE1LD_1LB1LF_1LE0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LA_0RE1RD_1RB1RF_1RE0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RE1LA_1LA0LC_1RF1RG_1LD1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0LE1RA_1RA0RC_1LF1LG_1RD1LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1LE0LA_1LA1RG_1RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_---1RD_1RE0RA_1RA1LG_1LA0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_04 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_0RG0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_0LG0RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD---_1LA0RE_1RD1LF_0LG0LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD---_1RA0LE_1LD1RF_0RG0RA_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_06 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RD0LC_1LA0LG_1RF---_0RF0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1LD0RC_1RA0RG_1LF---_0LF0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0LD_0LB0RB_1RF1LF_1RA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0RD_0RB0LB_1LF1RF_1LA0RF_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG1LD_1RE---_0LE1LF_0LC0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG1RD_1LE---_0RE1RF_0RC0RF_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_09 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RE_1LB0RB_1LG0LF_0RD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LE_1RB0LB_1RG0RF_0LD1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_1RE---_1LA0RG_0LF1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RB_1LE---_1RA0LG_0RF1RB_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RF_1RE---_1LF0RG_1LG0LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LF_1LE---_1RF0LG_1RG0RF_0LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_12 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RA_1RE1LD_1LA0RC_---1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD1LA_1LE1RD_1RA0LC_---1RG_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_13 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_14 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_1LC0RB_0RB0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_1RC0LB_0LB0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4565_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_0RE1RD_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_0LE1LD_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_17 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LA_1RE---_1LC1RG_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD1RA_1LE---_1RC1LG_0RA0RF_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_18 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RG_1LA---_0RC1LA_1LB0LB_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD1LG_1RA---_0LC1RA_1RB0RB_1LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_19 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LE0LA_1LF0LD_1RG1LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RE0RA_1RF0RD_1LG1RD_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4565_20 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RA_1LE0RF_1LA0LD_1LD---_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LA_1RE0LF_1RA0RD_1RD---_1RE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_---0RB_0RB0LF_1LC0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_---0LB_0LB0RF_1RC0LB_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_1RA0LE_0RF0LF_0RC1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RA0RD_1LA0RE_0LF0RF_0LC1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0RD_---0LE_0LC0LE_1LA0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0LD_---0RE_0RC0RE_1RA0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4565_24 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RG1LD_1RE1LF_1LE0LD_1LC---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LG1RD_1LE1RF_1RE0RD_1RC---_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
