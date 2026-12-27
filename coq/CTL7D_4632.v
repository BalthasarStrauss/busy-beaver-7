(* CTL7D_4632.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4632) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA0LF_0RD1LC_0LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA0RF_0LD1RC_0RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA1LF_0RD1LC_0LG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA1RF_0LD1RC_0RG0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA1LG_0LA1LF_0RG1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA1RG_0RA1RF_0LG1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LE_0LE0LF_0RA1LC_1LD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RE_0RE0RF_0LA1RC_1RD0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RF_1LA1LG_1LF---_1LD0RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LF_1RA1RG_1RF---_1RD0LC_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0LD_1RE0LC_1LF0RD_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0RD_1LE0RC_1RF0LD_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_06 : ~halts (TM_from_str "1RB0LE_1LC---_1LE1RD_0RC1LA_1RF0LD_0LC1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RE1LD_0LC1RA_1LF0RD_0RC1RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_07 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG0LD_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG0RD_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_08 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RA_1LF1LE_0RC0LD_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LA_1RF1RE_0LC0RD_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LD1LD_1RE1LA_1LG1RA_1RC0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RD1RD_1LE1RA_1RG1LA_1LC0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_10 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RD1LC_0RE1RD_1LF1RE_0LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RA_1LD1RC_0LE1LD_1RF1LE_0RG1RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_11 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0LE_1LC1LE_0RA0LG_0LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0RE_1RC1RE_0LA0RG_0RA1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_12 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD1RA_1LE---_0LA1LE_1LE0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD1LA_1RE---_0RA1RE_1RE0LG_1RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0RD_1RA1RC_1LF1LG_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0LD_1LA1LC_1RF1RG_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RF0LD_1LA0LE_---1LD_1LG0RC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LF0RD_1RA0RE_---1RD_1RG0LC_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_15 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LA_1LE0RF_1RC0LC_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1RA_1RE0LF_1LC0RC_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LG_1LE1LD_0RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RG_1RE1RD_0LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_1RE0RG_1LA1LF_1LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LB_1LE0LG_1RA1RF_1RB0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4632_18 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LD_0RC0RF_1LA1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RD_0LC0LF_1RA1LG_1LC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD---_1RE0LF_1LF0RA_0LD1LD_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD---_1LE0RF_1RF0LA_0RD1RD_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0LE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_21 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RB1RE_1RD0LF_1LA1LF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RD_1LB1LE_1LD0RF_1RA1RF_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_22 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_1LE1RC_1RF0LE_1LA0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_1RE1LC_1LF0RE_1RA0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_23 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1LG1LE_0LA0LF_0LD---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1RG1RE_0RA0RF_0RD---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4632_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1LC_1RA0LE_---1LF_1LD0RE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD1RC_1LA0RE_---1RF_1RD0LE_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
