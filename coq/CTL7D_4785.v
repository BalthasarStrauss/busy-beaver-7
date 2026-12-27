(* CTL7D_4785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_00 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1RE1LF_0LD1LG_1LD0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1LE1RF_0RD1RG_1RD0RB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1RD_1LF1LE_1LD0LD_0RG0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---1LD_1RF1RE_1RD0RD_0LG0RB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1RC1LE_1RF0LD_0RA0LF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_1LC1RE_1LF0RD_0LA0RF_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1RE0RB_1LB0LF_1LE1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1LE0LB_1RB0RF_1RE1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RD_---1RE_1RF1LE_1RG0LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LD_---1LE_1LF1RE_1LG0RF_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RD_1RF0RE_---1LC_1RG0LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LD_1LF0LE_---1RC_1LG0RF_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_06 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RE_1RA0LE_0RF0LD_1LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LE_1LA0RE_0LF0RD_1RE0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_07 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD1RA_1RE0LE_1LB1RF_0RD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0RD1LA_1LE0RE_1RB1LF_0LD0RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---0LE_0LF0LF_1LB1LC_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---0RE_0RF0RF_1RB1RC_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_09 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD1LF_0RE1RE_1LB0RA_---0LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1LD1RF_0LE1LE_1RB0LA_---0RG_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RE_1RA0LE_0RF0LD_1LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LE_1LA0RE_0LF0RD_1RE0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_11 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RD0LD_1RE0RG_1LF0RA_1RC1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1LD0RD_1LE0LG_1RF0LA_1LC1RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_12 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RF_1LB1RB_0LA1LD_0RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LF_1RB1LB_0RA1RD_0LB1LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4785_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD---_1LE0LE_0LF1LD_1LA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD---_1RE0RE_0RF1RD_1RA0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RE_1LE0LG_1RF0LD_---0RA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LE_1RE0RG_1LF0RD_---0LA_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_15 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RE_1LE0LG_1RF0LD_---1LB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LE_1RE0RG_1LF0RD_---1RB_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_16 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD0LF_0RE1LC_1LD1RE_0LA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD0RF_0LE1RC_1RD1LE_0RA1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_17 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LF1LG_---1RD_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RF1RG_---1LD_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_18 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LD0LF_0LB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RD0RF_0RB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_19 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_0RC0LD_0LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_0LC0RD_0RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RF_1RE0LD_1LF0LC_1RG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LF_1LE0RD_1RF0RC_1LG0RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RF_1RE1RA_0LA1LE_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LF_1LE1LA_0RA1RE_1LG0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RG_1RE0RE_1RC0LF_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LG_1LE0LE_1LC0RF_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_23 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LD1LA_1LE---_0LG1RF_1LD0RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0RD1RA_1RE---_0RG1LF_1RD0LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4785_24 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RE1LD_0LC1LG_0LF1RE_1RG0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LE1RD_0RC1RG_0RF1LE_1LG0RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
