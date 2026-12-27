(* CTL7D_2692.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2692) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2692_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LB1LD_1RE0LA_0RC0RE_0LA0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RB1RD_1LE0RA_0LC0LE_0RA0LB_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1RB1RD_1RE0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1LB1LD_1LE0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_03 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0LD_1RE0LE_1RF0LB_1LA0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0RD_1LE0RE_1LF0RB_1RA0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LA_1RB0RE_1RF1RA_0LC0LA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---1RA_1LB0LE_1LF1LA_0RC0RA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_05 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_1LE0LD_1RF0LE_1RF0RB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_1RE0RD_1LF0RE_1LF0LB_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_1LA0LG_1RF0LF_1RD1LB_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD---_1RA0RG_1LF0RF_1LD1RB_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_07 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0LD_1LA0LC_1RC1RF_0RE0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0RD_1RA0RC_1LC1LF_0LE0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2692_08 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RG_1RE---_1LF1RB_1RE1LA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1LG_1LE---_1RF1LB_1LE1RA_1RF0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_09 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LF_1RC1LE_0LA0LD_1RB1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RF_1LC1RE_0RA0RD_1LB1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_10 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RB_---1LE_1RC1LA_1RG1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LB_---1RE_1LC1RA_1LG1LE_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD1RA_1RB0LE_---1RF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD1LA_1LB0RE_---1LF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_12 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD---_0RE0RA_1LF1LE_0LG0LD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD---_0LE0LA_1RF1RE_0RG0RD_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_13 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0RD_1LE1LG_1RA0RF_---1LC_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD0LD_1RE1RG_1LA0LF_---1RC_0RF1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD1LF_0RE1LA_0LF1RF_1LC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD1RF_0LE1RA_0RF1LF_1RC1LG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_15 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LD1LD_1RE0LF_0RD1LA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_0RD1RD_1LE0RF_0LD1RA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_16 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_0RG0RF_1LC1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_0LG0LF_1RC1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2692_17 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_1LD1RE_---0RF_0RC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_1RD1LE_---0LF_0LC1LG_1LA1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_18 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LD1LD_1LA0LF_1RD0RE_0LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RD1RD_1RA0RF_1LD0LE_0RG1RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_19 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA0LC_0RE0LC_0RB0RF_0LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA0RC_0LE0RC_0LB0LF_0RB0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF1RG_1LA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF1LG_1RA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_21 : ~halts (TM_from_str "1RB1RA_1LC1LA_---0LD_1LE1LE_1LF0LC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_---0RD_1RE1RE_1RF0RC_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_22 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD0LC_1RE1RD_1RB0RF_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1RD0RC_1LE1LD_1LB0LF_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD0LC_1LE0RF_0LA1LB_1RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD0RC_1RE0LF_0RA1RB_1LA1LG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2692_24 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RE0LD_1LC0LD_1RA1RF_0RC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LE0RD_1RC0RD_1LA1LF_0LC1RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
