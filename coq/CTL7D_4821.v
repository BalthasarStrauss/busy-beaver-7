(* CTL7D_4821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LE_0LF1LC_0LC0RG_0LG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RE_0RF1RC_0RC0LG_0RG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LE_0LF1LC_1RD0RG_0LG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RE_0RF1RC_1LD0LG_0RG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LF_1LE0RE_1RA0LF_1LC0LC_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RF_1RE0LE_1LA0RF_1RC0RC_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1RC1LE_1RF0LD_0RA0LF_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_1LC1RE_1LF0RD_0LA0RF_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0LE_1LB1RA_1RA1LF_0RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0RE_1RB1LA_1LA1RF_0LG1RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_05 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1RF_1RA0LE_1LD0LD_1LG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1LF_1LA0RE_1RD0RD_1RG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_06 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RE_1RA0LE_0RF0LD_0LC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LE_1LA0RE_0LF0RD_0RC0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD1RA_1LB1RE_0RF0LF_1RD0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD1LA_1RB1LE_0LF0RF_1LD0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1RE_1LE0RF_1LB0LD_1RC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD1LE_1RE0LF_1RB0RD_1LC0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_09 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_0RE0LC_1LA1LE_0LA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_0LE0RC_1RA1RE_0RA0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_11 : ~halts (TM_from_str "1RB1LA_0LC0RC_0RA0LD_1LE---_1LF0LG_0RE1LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LC_0LA0RD_1RE---_1RF0RG_0LE1RD_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_12 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LD1LC_1RE0RA_1RF---_1LG1RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LD_0RD1RC_1LE0LA_1LF---_1RG1LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD1LC_1RA0LF_1RD1LF_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1RD1RC_1LA0RF_1LD1RF_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4821_14 : ~halts (TM_from_str "1RB1LA_0RC0LD_1RD0RG_0RE0LB_1LF0RA_1RA---_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1LD0LG_0LE0RB_1RF0LA_1LA---_1LC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_15 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_0LF1RC_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_0RF1LC_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_16 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_0LF1RC_1RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_0RF1LC_1LG1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LG_0LE0RA_0LA1LF_1LE---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1LD0RG_0RE0LA_0RA1RF_1RE---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_18 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE1RG_1LF0LA_---1LD_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE1LG_1RF0RA_---1RD_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_19 : ~halts (TM_from_str "1RB1LA_0RC1LG_0RD0LA_0LE1RG_1RF0LB_1RG---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_0LD0RA_0RE1LG_1LF0RB_1LG---_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LD0LF_0RE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RD0RF_0LE1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RE_0LA0LF_0LF1RG_---1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LE_0RA0RF_0RF1LG_---1RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RE_1LC0RF_---1RF_1RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LE_1RC0LF_---1LF_1LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RF_1LE1LA_0LA1LE_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LF_1RE1RA_0RA1RE_1LG0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4821_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RF_1LE1RA_0LA1LE_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LF_1RE1LA_0RA1RE_1LG0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
